import SFT.Filler.Filler
import SFT.Orbit.FamilyTools
import Polyfold.Chapter3.StrongBundleSections

/-!
# The filled section at a periodic orbit is a filling

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.4 and 3.1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, §18.3.

`SpliceFiller P E F`: families of sc-operators `π_p : E → E`, `ρ_p : F → F`, `G_p : E → F`, `p ∈ D`, in the class `IsScFam n` for every `n`,
with, for `p ∈ D ∩ C`, `π_p² = π_p`, `ρ_p² = ρ_p`, `ρ_p G_p = 0`, `G_p π_p = 0`, `G_p h = 0 → π_p h = h` and `G_p(E₀) ⊇ ker ρ_p`.

* `S.retr h₀ : ((p, k), ξ) ↦ ((p, π_p(h₀ + k) - h₀), ρ_p ξ)`, the strong bundle retraction in coordinates centred at a point `(0, h₀)`;
  **`S.isStrongBundleRetraction`**.
* `S.fill b h₀ : (p, k) ↦ b(p, π_p(h₀ + k)) + G_p(h₀ + k)`.
* **`S.isFilledVersion`**: for every sc-smooth section `b` over the retract `{(p, h) | π_p h = h}`, `p` in the partial quadrant `C`, and
  every smooth point `(0, h₀)` of the retract, `S.fill b h₀` is a filled version of `b` at `(0, h₀)`.  The point `p = 0` is no restriction: a
  translation in `p` changes the families only.
* **`S.ker_scDeriv`**: the kernel of the linearization of the base retraction consists of the `(0, k)` with `π_0 k = 0`; so the parameters
  do not appear in the third condition.
* **`NeckData.spliceFiller`**, **`NeckData.isFilledVersion`**: the case of a periodic orbit, under the statement (F) `NeckData.IsoAt`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {E F : ScBanach}

/-! ## 1. Linearizations -/

/-- The derivative along a line in the domain. -/
lemma scDeriv_line {X Y : ScBanach} {U : Set (X 0)} {f : X 0 → Y 0} (hf : IsSc1 U f) {x : X 1} (hx : X.toBase 1 x ∈ U) (v : X 1)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), X.toBase 1 (x + t • v) ∈ U) {w : Y 0} (h : HasDerivAt (fun t : ℝ => f (X.toBase 1 (x + t • v))) w 0) :
    scDeriv U f x (X.toBase 1 v) = w := by
  have h1 := hf.isSc1With_scDeriv.hasFDerivWithinAt x hx
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h3 : HasFDerivWithinAt (f ∘ X.toBase 1) ((scDeriv U f x).comp (X.toBase 1)) (X.lvlSet U 1) (x + (0 : ℝ) • v) := by
    rwa [zero_smul, add_zero]
  have h4 : HasDerivAt (fun t : ℝ => f (X.toBase 1 (x + t • v))) (((scDeriv U f x).comp (X.toBase 1)) v) 0 :=
    HasFDerivWithinAt.comp_hasDerivAt (l := f ∘ X.toBase 1) (0 : ℝ) h3 h2 hl
  exact h4.unique h

/-- The linearization in the directions of the second factor, in which the map is affine. -/
lemma scDeriv_snd {Y : ScBanach} {U : Set (((ScBanach.const P).prod E) 0)} {f : ((ScBanach.const P).prod E) 0 → Y 0} (hf : IsSc1 U f)
    (h0 : (0 : ((ScBanach.const P).prod E) 0) ∈ U) (T : E 0 →L[ℝ] Y 0)
    (hl : ∀ k : E 0, ∀ᶠ t in 𝓝 (0 : ℝ), (((0 : P), t • k) : ((ScBanach.const P).prod E) 0) ∈ U)
    (hT : ∀ k : E 0, (((0 : P), k) : ((ScBanach.const P).prod E) 0) ∈ U → f (((0 : P), k) : ((ScBanach.const P).prod E) 0) = f 0 + T k) (k : E 0) :
    scDeriv U f 0 (((0 : P), k) : ((ScBanach.const P).prod E) 0) = T k := by
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have hc : Continuous fun k : E 0 => scDeriv U f 0 (((0 : P), k) : ((ScBanach.const P).prod E) 0) :=
    (scDeriv U f 0).continuous.comp (continuous_const.prodMk continuous_id)
  refine congrFun (hd.equalizer hc T.continuous (funext fun y => ?_)) k
  have e : ∀ t : ℝ, ((ScBanach.const P).prod E).toBase 1 (0 + t • (((0 : P), y) : ((ScBanach.const P).prod E) 1)) =
      (((0 : P), t • E.toBase 1 y) : ((ScBanach.const P).prod E) 0) := fun t => by
    rw [zero_add, map_smul, ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext (smul_zero t) rfl
  have e1 := e 1
  rw [zero_add, one_smul, one_smul] at e1
  have h := scDeriv_line (Y := Y) hf (x := 0) (by rw [map_zero]; exact h0) (((0 : P), y) : ((ScBanach.const P).prod E) 1)
    (by simp only [e]; exact hl _) (w := T (E.toBase 1 y)) (by
      have h2 : HasDerivAt (fun t : ℝ => f 0 + t • T (E.toBase 1 y)) (T (E.toBase 1 y)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T (E.toBase 1 y))).const_add (f 0)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hl (E.toBase 1 y)] with t ht
      rw [e, hT _ ht, map_smul])
  rw [e1] at h
  exact h

/-- The first component of the linearization of a map over `P`. -/
lemma scDeriv_fst {U : Set (((ScBanach.const P).prod E) 0)} (hU : IsScDomain ((ScBanach.const P).prod E) U)
    {f : ((ScBanach.const P).prod E) 0 → ((ScBanach.const P).prod E) 0} (hf : IsSc1 (F := (ScBanach.const P).prod E) U f)
    (hf1 : ∀ x ∈ U, (f x).1 = x.1) (h0 : (0 : ((ScBanach.const P).prod E) 0) ∈ U) (v : ((ScBanach.const P).prod E) 0) :
    (scDeriv (F := (ScBanach.const P).prod E) U f 0 v).1 = v.1 := by
  have hx : (0 : ((ScBanach.const P).prod E) 1) ∈ ((ScBanach.const P).prod E).lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  set p1 : ((ScBanach.const P).prod E) 0 →L[ℝ] P := ContinuousLinearMap.fst ℝ P (E 0)
  have h1 := p1.hasFDerivAt.comp_hasFDerivWithinAt (0 : ((ScBanach.const P).prod E) 1) (hf.isSc1With_scDeriv.hasFDerivWithinAt 0 hx)
  have h2 : HasFDerivWithinAt (p1 ∘ ((ScBanach.const P).prod E).toBase 1) (p1.comp (((ScBanach.const P).prod E).toBase 1)) (((ScBanach.const P).prod E).lvlSet U 1) 0 := (p1.comp (((ScBanach.const P).prod E).toBase 1)).hasFDerivWithinAt
  have h3 := (hU.uniqueDiffWithinAt 1 0 hx).eq (h1.congr (fun y hy => (hf1 _ hy).symm) (hf1 _ hx).symm) h2
  have hd : DenseRange (((ScBanach.const P).prod E).toBase 1) := ((ScBanach.const P).prod E).denseRange_inclK 0 1
  exact congrFun (hd.equalizer (p1.continuous.comp (scDeriv (F := (ScBanach.const P).prod E) U f 0).continuous) p1.continuous
    (funext fun y => congrArg (fun L : ((ScBanach.const P).prod E) 1 →L[ℝ] P => L y) h3)) v

/-- A constant map with smooth value is sc-smooth. -/
lemma isScSmooth_constant {X Y : ScBanach} {U : Set (X 0)} (hU : IsScDomain X U) {c : Y 0} (hc : ∀ m, c ∈ range (Y.toBase m)) :
    IsScSmooth (E := X) (F := Y) U fun _ => c := by
  refine IsScSmooth.of_contDiffOn_levels hU (fun m _ _ => hc m) fun m => ?_
  obtain ⟨d, hd⟩ := hc m
  have : levelMap (fun _ : X 0 => c) m = fun _ => d := funext fun x => levelMap_eq_of_toBase_eq hd
  rw [this]; exact contDiffOn_const

/-! ## 2. Splicings with a filler -/

variable (P E F) in
/-- **A splicing with a filler**, over an open set `D` of the finite-dimensional space `P`. -/
structure SpliceFiller where
  /-- The set of the parameters. -/
  D : Set P
  isOpen_D : IsOpen D
  /-- The set over which the algebraic conditions are asked, a partial quadrant in the theorems. -/
  C : Set P
  /-- The projections in `E`. -/
  π : P → ScOperator E E
  /-- The projections in `F`. -/
  ρ : P → ScOperator F F
  /-- The filler. -/
  G : P → ScOperator E F
  smooth_π : ∀ n, IsScFam n P E E D π
  smooth_ρ : ∀ n, IsScFam n P F F D ρ
  smooth_G : ∀ n, IsScFam n P E F D G
  π_π : ∀ p ∈ D ∩ C, ∀ x, π p 0 (π p 0 x) = π p 0 x
  ρ_ρ : ∀ p ∈ D ∩ C, ∀ ξ, ρ p 0 (ρ p 0 ξ) = ρ p 0 ξ
  ρ_G : ∀ p ∈ D ∩ C, ∀ x, ρ p 0 (G p 0 x) = 0
  G_π : ∀ p ∈ D ∩ C, ∀ x, G p 0 (π p 0 x) = 0
  eq_of_G : ∀ p ∈ D ∩ C, ∀ x, G p 0 x = 0 → π p 0 x = x
  surj : ∀ p ∈ D ∩ C, ∀ ξ, ρ p 0 ξ = 0 → ∃ x, π p 0 x = 0 ∧ G p 0 x = ξ

namespace SpliceFiller

variable (S : SpliceFiller P E F)

/-- The base retraction `(p, h) ↦ (p, π_p h)`. -/
def base (x : P × E 0) : P × E 0 := (x.1, S.π x.1 0 x.2)

/-- The domain in `C ⊕ E`: the `(p, h)`, `p ∈ C ∩ D`, with `(p, h) ∈ V` and `(p, π_p h) ∈ V`. -/
def dom (V : Set (P × E 0)) : Set (P × E 0) := {x | x.1 ∈ S.C ∧ x.1 ∈ S.D ∧ x ∈ V ∧ S.base x ∈ V}

/-- The coordinates centred at `(0, h₀)`. -/
def tr (h₀ : E 0) (x : P × E 0) : P × E 0 := (x.1, h₀ + x.2)

/-- The domain in the coordinates centred at `(0, h₀)`. -/
def cdom (V : Set (P × E 0)) (h₀ : E 0) : Set (((ScBanach.const P).prod E) 0) := tr h₀ ⁻¹' S.dom V

/-- **The strong bundle retraction** `((p, k), ξ) ↦ ((p, π_p(h₀ + k) - h₀), ρ_p ξ)`. -/
def retr (h₀ : E 0) (y : ((ScBanach.const P).prod E) 0 × F 0) : ((ScBanach.const P).prod E) 0 × F 0 :=
  ((y.1.1, S.π y.1.1 0 (h₀ + y.1.2) - h₀), S.ρ y.1.1 0 y.2)

/-- **The filled section** `(p, k) ↦ b(p, π_p(h₀ + k)) + G_p(h₀ + k)`. -/
def fill (b : P × E 0 → F 0) (h₀ : E 0) (x : ((ScBanach.const P).prod E) 0) : F 0 := b (S.base (tr h₀ x)) + S.G x.1 0 (h₀ + x.2)

variable {S} {V : Set (P × E 0)} {h₀ : E 0}

lemma base_base {x : P × E 0} (hx : x.1 ∈ S.D ∩ S.C) : S.base (S.base x) = S.base x := Prod.ext rfl (S.π_π _ hx _)

lemma tr_r (x : ((ScBanach.const P).prod E) 0) : tr h₀ (StrongRetr.r (S.retr h₀) x) = S.base (tr h₀ x) :=
  Prod.ext rfl (add_sub_cancel h₀ _)

lemma continuousOn_base : ContinuousOn S.base {x | x.1 ∈ S.D} :=
  continuousOn_fst.prodMk (isScSmooth_famMap S.isOpen_D S.smooth_π).isSc1.isSc0.continuousOn_base

/-- The part of the domain which does not refer to `C` is open. -/
lemma isOpen_dom (hV : IsOpen V) : IsOpen {x : P × E 0 | x.1 ∈ S.D ∧ x ∈ V ∧ S.base x ∈ V} := by
  have h1 : IsOpen {x : P × E 0 | x.1 ∈ S.D} := S.isOpen_D.preimage continuous_fst
  have h2 := (continuousOn_base (S := S)).isOpen_inter_preimage h1 hV
  have h3 := h2.inter hV
  convert h3 using 1
  ext x
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

variable (h₀) in
lemma relOpen (hC : IsPartialQuadrant (ScBanach.const P) S.C) (hV : IsOpen V) :
    IsRelOpenInQuadrant ((ScBanach.const P).prod E) (S.C ×ˢ (univ : Set (E 0))) (S.cdom V h₀) := by
  refine ⟨hC.prod_univ E, tr h₀ ⁻¹' {x : P × E 0 | x.1 ∈ S.D ∧ x ∈ V ∧ S.base x ∈ V}, (isOpen_dom hV).preimage
    (continuous_fst.prodMk (continuous_const.add continuous_snd)), ?_⟩
  ext x
  exact ⟨fun h => ⟨h.2, h.1, mem_univ _⟩, fun h => ⟨h.2.1, h.1⟩⟩

lemma isScDomain_dom (hC : IsPartialQuadrant (ScBanach.const P) S.C) (hV : IsOpen V) :
    IsScDomain ((ScBanach.const P).prod E) (S.dom V) := by
  have h := (relOpen (S := S) (0 : E 0) hC hV).isScDomain
  have e : S.cdom V 0 = S.dom V := by
    ext x
    have : tr (0 : E 0) x = x := Prod.ext rfl (zero_add _)
    change tr (0 : E 0) x ∈ S.dom V ↔ _
    rw [this]
  rwa [e] at h

variable (S) in
/-- **`retr` is a strong bundle retraction**, for every smooth `h₀`. -/
theorem isStrongBundleRetraction (hC : IsPartialQuadrant (ScBanach.const P) S.C) (hV : IsOpen V) (hh : ∀ m, h₀ ∈ range (E.toBase m)) :
    IsStrongBundleRetraction (E := (ScBanach.const P).prod E) (F := F) (S.cdom V h₀) (S.retr h₀) := by
  have hU := relOpen (S := S) h₀ hC hV
  have hbase : ∀ G : ScBanach, IsScSmooth (E := ((ScBanach.const P).prod E).prod G) (F := (ScBanach.const P).prod E)
      (S.cdom V h₀ ×ˢ univ) fun y => (y.1.1, S.π y.1.1 0 (h₀ + y.1.2) - h₀) := fun G => by
    have hd := (hU.prod_univ G).isScDomain
    have f1 := (((fstSc _ _).comp (fstSc _ _) : ScOperator (((ScBanach.const P).prod E).prod G) _)).isScSmooth hd
    have f2 := (((sndSc _ _).comp (fstSc _ _) : ScOperator (((ScBanach.const P).prod E).prod G) _)).isScSmooth hd
    have f3 := isScSmooth_family_comp hd S.isOpen_D S.smooth_π f1 ((isScSmooth_constant hd hh).add hd f2) fun y hy => hy.1.2.1
    exact (f1.scPair hd (f3.sub hd (isScSmooth_constant hd hh))).congr hd fun _ _ => rfl
  have hm : ∀ x ∈ S.cdom V h₀, ((x.1, S.π x.1 0 (h₀ + x.2) - h₀) : P × E 0) ∈ S.cdom V h₀ := fun x hx => by
    have e : tr h₀ ((x.1, S.π x.1 0 (h₀ + x.2) - h₀) : P × E 0) = S.base (tr h₀ x) := tr_r (S := S) x
    change tr h₀ _ ∈ S.dom V
    rw [e]
    exact ⟨hx.1, hx.2.1, hx.2.2.2, by rw [base_base ⟨hx.2.1, hx.1⟩]; exact hx.2.2.2⟩
  refine { mapsTo := fun y hy => ⟨hm _ hy.1, mem_univ _⟩, fst_independent := fun _ _ _ _ => rfl, fiber_linear := fun x _ => ⟨map_add (S.ρ x.1 0), map_smul (S.ρ x.1 0)⟩,
           preserves_filtration := ?_, isScSmooth_zero := ?_, isScSmooth_one := ?_, idem := ?_ }
  · rintro m k - x - ⟨w, hw⟩ ξ ⟨η, rfl⟩
    obtain ⟨c, hc⟩ := hh m
    refine ⟨⟨(w.1, S.π w.1 m (c + w.2) - c), ?_⟩, ⟨S.ρ x.1 k η, (S.ρ x.1).toBase_comm k η⟩⟩
    have e : ((ScBanach.const P).prod E).toBase m w = (w.1, E.toBase m w.2) := by rw [ScBanach.prod_toBase, ScBanach.const_toBase]
    rw [ScBanach.prod_toBase, ScBanach.const_toBase, ← hw, e]
    refine Prod.ext rfl ?_
    change E.toBase m (S.π w.1 m (c + w.2) - c) = S.π w.1 0 (h₀ + E.toBase m w.2) - h₀
    rw [map_sub, (S.π w.1).toBase_comm, map_add, hc]
  · have hd := (hU.prod_univ F).isScDomain
    have f1 := (((fstSc _ _).comp (fstSc _ _) : ScOperator (((ScBanach.const P).prod E).prod F) _)).isScSmooth hd
    have f2 := isScSmooth_family_comp hd S.isOpen_D S.smooth_ρ f1 ((sndSc _ _).isScSmooth hd) fun y hy => hy.1.2.1
    exact ((hbase F).scPair hd f2).congr hd fun _ _ => rfl
  · have hd := (hU.prod_univ F.shift).isScDomain
    have f1 := (((fstSc _ _).comp (fstSc _ _) : ScOperator (((ScBanach.const P).prod E).prod F.shift) _)).isScSmooth hd
    have f2 := isScSmooth_family_comp hd S.isOpen_D (fun n => (S.smooth_ρ n).shift) f1 ((sndSc _ _).isScSmooth hd) fun y hy => hy.1.2.1
    have f3 := (hbase F.shift).scPair hd f2
    refine IsScSmooth.congr hd (fun y _ => ?_) f3
    refine Prod.ext rfl ?_
    change S.ρ y.1.1 1 y.2 = Function.invFun (F.toBase 1) (S.ρ y.1.1 0 (F.toBase 1 y.2))
    rw [← (S.ρ y.1.1).toBase_comm]
    exact (Function.leftInverse_invFun (F.toBase_injective 1) _).symm
  · rintro ⟨x, ξ⟩ ⟨hx, -⟩
    refine Prod.ext (Prod.ext rfl ?_) (S.ρ_ρ _ ⟨hx.2.1, hx.1⟩ _)
    change S.π x.1 0 (h₀ + (S.π x.1 0 (h₀ + x.2) - h₀)) - h₀ = _
    rw [add_sub_cancel]; exact congrArg (· - h₀) (S.π_π _ ⟨hx.2.1, hx.1⟩ _)

/-- `(0, h₀)` as a point of the domain. -/
lemma zero_mem (h1 : (0 : P) ∈ S.C) (h2 : (0 : P) ∈ S.D) (h3 : ((0 : P), h₀) ∈ V) (h4 : S.π 0 0 h₀ = h₀) :
    (0 : ((ScBanach.const P).prod E) 0) ∈ S.cdom V h₀ := by
  have e : tr h₀ (0 : P × E 0) = (0, h₀) := Prod.ext rfl (add_zero _)
  have e2 : S.base ((0 : P), h₀) = (0, h₀) := Prod.ext rfl h4
  change tr h₀ (0 : P × E 0) ∈ S.dom V
  rw [e]
  exact ⟨h1, h2, h3, by rw [e2]; exact h3⟩

section Lin

variable (hC : IsPartialQuadrant (ScBanach.const P) S.C) (hV : IsOpen V) (hh : ∀ m, h₀ ∈ range (E.toBase m)) (h1 : (0 : P) ∈ S.C)
  (h2 : (0 : P) ∈ S.D) (h3 : ((0 : P), h₀) ∈ V) (h4 : S.π 0 0 h₀ = h₀)
include hC hV hh h1 h2 h3 h4

omit hC hh in
lemma line_mem (k : E 0) : ∀ᶠ t in 𝓝 (0 : ℝ), (((0 : P), t • k) : ((ScBanach.const P).prod E) 0) ∈ S.cdom V h₀ := by
  have h := zero_mem h1 h2 h3 h4
  have hc : Continuous fun t : ℝ => tr h₀ ((0 : P), t • k) := continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have h5 := (isOpen_dom (S := S) hV).preimage hc
  have h6 : (0 : ℝ) ∈ (fun t : ℝ => tr h₀ ((0 : P), t • k)) ⁻¹' {x : P × E 0 | x.1 ∈ S.D ∧ x ∈ V ∧ S.base x ∈ V} := by
    change tr h₀ ((0 : P), (0 : ℝ) • k) ∈ {x : P × E 0 | x.1 ∈ S.D ∧ x ∈ V ∧ S.base x ∈ V}
    rw [zero_smul]; exact h.2
  filter_upwards [h5.mem_nhds h6] with t ht
  exact ⟨h1, ht⟩

lemma isSc1_r : IsSc1 (F := (ScBanach.const P).prod E) (S.cdom V h₀) (StrongRetr.r (S.retr h₀)) := by
  have hd := (relOpen (S := S) h₀ hC hV).isScDomain
  have f1 := (fstSc (ScBanach.const P) E).isScSmooth hd
  have f2 := (sndSc (ScBanach.const P) E).isScSmooth hd
  have f3 := isScSmooth_family_comp hd S.isOpen_D S.smooth_π f1 ((isScSmooth_constant hd hh).add hd f2) fun y hy => hy.2.1
  exact ((f1.scPair hd (f3.sub hd (isScSmooth_constant hd hh))).congr hd fun _ _ => rfl).isSc1

/-- **The kernel of the linearization of the base retraction** at `(0, h₀)` consists of the `(0, k)` with `π_0 k = 0`. -/
theorem ker_scDeriv (v : ((ScBanach.const P).prod E) 0) :
    scDeriv (F := (ScBanach.const P).prod E) (S.cdom V h₀) (StrongRetr.r (S.retr h₀)) 0 v = 0 ↔ v.1 = 0 ∧ S.π 0 0 v.2 = 0 := by
  have h0 := zero_mem h1 h2 h3 h4
  have hf := isSc1_r hC hV hh h1 h2 h3 h4
  have e1 := scDeriv_fst (relOpen (S := S) h₀ hC hV).isScDomain hf (fun _ _ => rfl) h0 v
  have e2 : ∀ k : E 0, scDeriv (F := (ScBanach.const P).prod E) (S.cdom V h₀) (StrongRetr.r (S.retr h₀)) 0
      (((0 : P), k) : ((ScBanach.const P).prod E) 0) = ((0 : P), S.π 0 0 k) := fun k => by
    refine scDeriv_snd (Y := (ScBanach.const P).prod E) hf h0 ((ContinuousLinearMap.inr ℝ P (E 0)).comp (S.π 0 0))
      (line_mem hV h1 h2 h3 h4) (fun k _ => ?_) k
    refine Prod.ext (add_zero (0 : P)).symm ?_
    change S.π 0 0 (h₀ + k) - h₀ = S.π 0 0 (h₀ + 0) - h₀ + S.π 0 0 k
    rw [map_add, add_zero]; abel
  constructor
  · intro h
    have h5 : v.1 = 0 := e1.symm.trans (congrArg Prod.fst h)
    have h6 : v = ((0 : P), v.2) := Prod.ext h5 rfl
    refine ⟨h5, ?_⟩
    rw [h6, e2] at h
    exact congrArg Prod.snd h
  · rintro ⟨h5, h6⟩
    have h7 : v = ((0 : P), v.2) := Prod.ext h5 rfl
    rw [h7, e2, h6]; rfl

/-- **The filled section is a filled version** of the section `b` over the retract `{(p, h) | π_p h = h}`, `p ∈ C`, at the smooth point
`(0, h₀)`: Definition 3.1.6 with the three conditions of Definition 3.1.4. -/
theorem isFilledVersion {b : P × E 0 → F 0}
    (hb : IsScSmooth (E := (ScBanach.const P).prod E) (F := F) (S.dom V) fun x => b (S.base x))
    (hbρ : ∀ x ∈ S.dom V, S.ρ x.1 0 (b (S.base x)) = b (S.base x)) :
    IsFilledVersion (relOpen h₀ hC hV) (S.isStrongBundleRetraction hC hV hh) (zero_mem h1 h2 h3 h4) (fun x => b (tr h₀ x))
      (S.fill b h₀) := by
  have hU := relOpen (S := S) h₀ hC hV
  have hd := hU.isScDomain
  have h0 := zero_mem h1 h2 h3 h4
  have f1 := (fstSc (ScBanach.const P) E).isScSmooth hd
  have f2 := (isScSmooth_constant hd hh).add hd ((sndSc (ScBanach.const P) E).isScSmooth hd)
  have f3 : IsScSmooth (E := (ScBanach.const P).prod E) (F := F) (S.cdom V h₀) fun x => S.G x.1 0 (h₀ + x.2) :=
    isScSmooth_family_comp hd S.isOpen_D S.smooth_G f1 f2 fun y hy => hy.2.1
  have hd' := isScDomain_dom (S := S) hC hV
  have f4 : IsScSmooth (E := (ScBanach.const P).prod E) (F := F) (S.cdom V h₀) fun x => b (S.base (tr h₀ x)) :=
    (IsScSmooth.comp hd hd' hb (f1.scPair hd f2) fun x hx => hx).congr hd fun _ _ => rfl
  have key : ∀ x ∈ S.cdom V h₀, S.fill b h₀ x - StrongRetr.ρ (S.retr h₀) (StrongRetr.r (S.retr h₀) x) (S.fill b h₀ x) =
      S.G x.1 0 (h₀ + x.2) := fun x hx => by
    change _ - S.ρ x.1 0 (b (S.base (tr h₀ x)) + S.G x.1 0 (h₀ + x.2)) = _
    rw [map_add, show S.ρ x.1 0 (S.G x.1 0 (h₀ + x.2)) = 0 from S.ρ_G _ ⟨hx.2.1, hx.1⟩ _, add_zero, show S.ρ x.1 0 (b (S.base (tr h₀ x))) = _ from hbρ _ hx]
    exact add_sub_cancel_left _ _
  have f5 := (f3.congr hd fun x hx => (key x hx).symm).isSc1
  refine ⟨f4.add hd f3, Eventually.of_forall ?_, Eventually.of_forall ?_, f5, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have e : S.base (tr h₀ (StrongRetr.r (S.retr h₀) x)) = tr h₀ (StrongRetr.r (S.retr h₀) x) := by rw [tr_r, base_base ⟨hx.2.1, hx.1⟩]
    have e2 : S.G x.1 0 (h₀ + (S.π x.1 0 (h₀ + x.2) - h₀)) = 0 := by
      rw [add_sub_cancel]; exact S.G_π _ ⟨hx.2.1, hx.1⟩ _
    change _ = b (S.base (tr h₀ (StrongRetr.r (S.retr h₀) x))) + S.G x.1 0 (h₀ + (S.π x.1 0 (h₀ + x.2) - h₀))
    rw [e, e2, add_zero]
  · intro x hx h
    have h5 := key x hx
    rw [← h, sub_self] at h5
    have h6 : S.π x.1 0 (h₀ + x.2) = h₀ + x.2 := S.eq_of_G _ ⟨hx.2.1, hx.1⟩ _ h5.symm
    refine ⟨x, hx, Prod.ext rfl ?_⟩
    change S.π x.1 0 (h₀ + x.2) - h₀ = x.2
    rw [h6, add_sub_cancel_left]
  · set K₁ := LinearMap.ker ((scDeriv (F := (ScBanach.const P).prod E) (S.cdom V h₀) (StrongRetr.r (S.retr h₀)) 0 :
      ((ScBanach.const P).prod E) 0 →L[ℝ] ((ScBanach.const P).prod E) 0) : ((ScBanach.const P).prod E) 0 →ₗ[ℝ] ((ScBanach.const P).prod E) 0)
    set K₂ := LinearMap.ker ((StrongRetr.ρCLM (S.isStrongBundleRetraction hC hV hh) h0 : F 0 →L[ℝ] F 0) : F 0 →ₗ[ℝ] F 0)
    set L := scDeriv (S.cdom V h₀) (fun y => S.fill b h₀ y - StrongRetr.ρ (S.retr h₀) (StrongRetr.r (S.retr h₀) y) (S.fill b h₀ y)) 0
    have hK : ∀ v, v ∈ K₁ ↔ v.1 = 0 ∧ S.π 0 0 v.2 = 0 := ker_scDeriv hC hV hh h1 h2 h3 h4
    have hK₂ : ∀ ξ, ξ ∈ K₂ ↔ S.ρ 0 0 ξ = 0 := fun ξ => Iff.rfl
    have hL : ∀ k : E 0, L (((0 : P), k) : ((ScBanach.const P).prod E) 0) = S.G 0 0 k := by
      refine scDeriv_snd (Y := F) f5 h0 (S.G 0 0) (line_mem hV h1 h2 h3 h4) fun k hk => ?_
      have e3 : ∀ k : E 0, S.G 0 0 (h₀ + k) = S.G 0 0 k := fun k => by
        rw [map_add, ← h4, S.G_π _ ⟨h2, h1⟩, zero_add]
      refine (key _ hk).trans ((e3 k).trans ?_)
      refine Eq.trans ?_ (congrArg (· + S.G 0 0 k) (key 0 h0).symm)
      change _ = S.G 0 0 (h₀ + 0) + _
      rw [e3, map_zero, zero_add]
    have hv : ∀ v ∈ K₁, L v = S.G 0 0 v.2 := fun v hv => by
      have e : v = ((0 : P), v.2) := Prod.ext ((hK v).1 hv).1 rfl
      rw [e]; exact hL _
    have hm : ∀ v : K₁, (L.comp K₁.subtypeL) v ∈ K₂ := fun v => (hK₂ _).2 (by
      change S.ρ 0 0 (L v) = 0
      rw [hv v v.2]; exact S.ρ_G _ ⟨h2, h1⟩ _)
    have hc : CompleteSpace K₁ := (ContinuousLinearMap.isClosed_ker
      (scDeriv (F := (ScBanach.const P).prod E) (S.cdom V h₀) (StrongRetr.r (S.retr h₀)) 0)).completeSpace_coe
    have hc₂ : CompleteSpace K₂ := (ContinuousLinearMap.isClosed_ker (StrongRetr.ρCLM (S.isStrongBundleRetraction hC hV hh) h0)).completeSpace_coe
    refine ⟨ContinuousLinearEquiv.ofBijective ((L.comp K₁.subtypeL).codRestrict K₂ hm) (LinearMap.ker_eq_bot'.2 fun v hv0 => ?_)
      (LinearMap.range_eq_top.2 fun ξ => ?_), fun v => rfl⟩
    · have e1 : S.G 0 0 v.1.2 = 0 := (hv v v.2).symm.trans (congrArg Subtype.val hv0)
      obtain ⟨e2, e3⟩ := (hK v).1 v.2
      exact Subtype.ext (Prod.ext e2 ((S.eq_of_G _ ⟨h2, h1⟩ _ e1).symm.trans e3))
    · obtain ⟨x, e1, e2⟩ := S.surj _ ⟨h2, h1⟩ ξ ((hK₂ _).1 ξ.2)
      have hx : (((0 : P), x) : ((ScBanach.const P).prod E) 0) ∈ K₁ := (hK _).2 ⟨rfl, e1⟩
      exact ⟨⟨_, hx⟩, Subtype.ext ((hv _ hx).trans e2)⟩

end Lin

end SpliceFiller

/-! ## 3. A periodic orbit -/

/-- `π̂_a² = π̂_a`. -/
lemma rhoOp_idem {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
    (ha : ‖a‖ < 1 / 2) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    rhoOp ℓ δ h0 hmono hβ a m (rhoOp ℓ δ h0 hmono hβ a m x) = rhoOp ℓ δ h0 hmono hβ a m x := by
  by_cases h : a = 0
  · rw [h, rhoOp_zero]
  · rw [rhoOp_eq hβ m h ha x, map_sub, rhoOp_eq hβ m h ha (wedL _ _ _ _ _), antiL_wedL, sub_self, sub_zero, rhoOp_eq hβ m h ha x]

namespace NeckData

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P ι κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0)
  (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The splicing and its filler at a periodic orbit**, under the statement (F) for the parameters with `a(p) ≠ 0`. -/
def spliceFiller (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) :
    SpliceFiller P (pairSc (ℓ + 1) δ h0.le hmono ι) (pairSc ℓ δ h0.le hmono ι) where
  D := N.D
  isOpen_D := N.isOpen_D
  C := N.C
  π := N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ
  ρ p := rhoOp ℓ δ h0.le hmono hβ (N.a p)
  G := N.fillOp hℓ δ h0.le hmono hβ
  smooth_π _ := N.isScFam_projOp _ hβ h0 _
  smooth_ρ _ := N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono hβ _)
  smooth_G _ := N.isScFam_fillOp hℓ hβ h0 _
  π_π p hp x := N.projOp_idem _ hβ hp 0 x
  ρ_ρ p hp ξ := rhoOp_idem hβ (N.lt_half hp) 0 ξ
  ρ_G p hp x := N.rhoOp_fillOp hℓ hβ hp 0 x
  G_π p hp x := N.fillOp_projOp hℓ hβ hp 0 x
  eq_of_G p hp x := N.projOp_eq_self_of_fillOp hℓ hβ hp (hF p hp) 0 x
  surj p hp ξ hξ := N.exists_fillOp_eq hℓ hβ hp (hF p hp) 0 ξ hξ

/-- **The filled section at a periodic orbit is a filled version**, under the statement (F): the parameters `p` lie in the partial quadrant
`C` (`r ≥ 0` for the gluing parameter), and `b` is any sc-smooth section over the retract `{(p, h) | π_p h = h}` with
`π̂_{a(p)} b(p, h) = b(p, h)`.  Near `(0, h₀)` the filled section is `(p, k) ↦ b(p, π_p(h₀ + k)) + G_p(h₀ + k)`. -/
theorem isFilledVersion (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) {V : Set (P × (pairSc (ℓ + 1) δ h0.le hmono ι) 0)}
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono ι) 0} (hC : IsPartialQuadrant (ScBanach.const P) N.C) (hV : IsOpen V)
    (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono ι).toBase m)) (h1 : (0 : P) ∈ N.C) (h2 : (0 : P) ∈ N.D) (h3 : ((0 : P), h₀) ∈ V)
    (h4 : N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 0 h₀ = h₀) {b : P × (pairSc (ℓ + 1) δ h0.le hmono ι) 0 → (pairSc ℓ δ h0.le hmono ι) 0}
    (hb : IsScSmooth (E := (ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono ι)) (F := pairSc ℓ δ h0.le hmono ι)
      ((N.spliceFiller hℓ δ h0 hmono hβ hF).dom V) fun x => b ((N.spliceFiller hℓ δ h0 hmono hβ hF).base x))
    (hbρ : ∀ x ∈ (N.spliceFiller hℓ δ h0 hmono hβ hF).dom V, rhoOp ℓ δ h0.le hmono hβ (N.a x.1) 0
      (b ((N.spliceFiller hℓ δ h0 hmono hβ hF).base x)) = b ((N.spliceFiller hℓ δ h0 hmono hβ hF).base x)) :
    IsFilledVersion (SpliceFiller.relOpen h₀ hC hV) ((N.spliceFiller hℓ δ h0 hmono hβ hF).isStrongBundleRetraction hC hV hh)
      (SpliceFiller.zero_mem h1 h2 h3 h4) (fun x => b (SpliceFiller.tr h₀ x)) ((N.spliceFiller hℓ δ h0 hmono hβ hF).fill b h₀) :=
  SpliceFiller.isFilledVersion hC hV hh h1 h2 h3 h4 hb hbρ

end NeckData

end SFT.Filler
