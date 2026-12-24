import GWMemoir.General.VaryingStructures
import GWMemoir.General.GluedCharts
import GWMemoir.General.HolomorphicIsomorphism
import GWMemoir.NodalPair
import GWMemoir.CokernelSphere
import GWMemoir.SphereStability

/-!
# A sphere attached to a noded surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Section 2.1 and Remark 4.10 (p. 104).  When a sphere bubbles off at a point `x` of a noded
Riemann surface `(S, j, M, D)`, the domain of the limit is the disjoint union `S ⊔ S²` with the additional
nodal pair `{x, ∞}`.  If `x` is a nodal point or a marked point, its role passes to the point `0` of the
sphere.

* `chartInl`, `chartInr`: holomorphic charts of a disjoint union.
* `zetaS`, `etaS`, `stereo_mul`: the coordinates `ζ` and `1 / ζ` of the sphere.
* **`attach X x`**: the noded surface with a sphere attached at `x`; `nodal_cases`: its nodal points.
* `attachPar`: the plumbing parameters `2 r` at the new pair, `l c / r` at the pair of `x`.
* `AttachDisk`, **`attachDisks`**: the small disk structure on the new surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

/-! ## 1. Holomorphic charts of a disjoint union -/

section SumCharts

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'}

/-- A chart of the first summand. -/
def chartInl (φ : OpenPartialHomeomorph M ℂ) : OpenPartialHomeomorph (M ⊕ M') ℂ :=
  φ.lift_openEmbedding Topology.IsOpenEmbedding.inl

/-- A chart of the second summand. -/
def chartInr (φ : OpenPartialHomeomorph M' ℂ) : OpenPartialHomeomorph (M ⊕ M') ℂ :=
  φ.lift_openEmbedding Topology.IsOpenEmbedding.inr

variable {φ : OpenPartialHomeomorph M ℂ} {φ' : OpenPartialHomeomorph M' ℂ}

@[simp] lemma chartInl_apply (q : M) : (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (Sum.inl q) =
    φ q := OpenPartialHomeomorph.lift_openEmbedding_apply _ _

@[simp] lemma chartInr_apply (q : M') :
    (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ) (Sum.inr q) = φ' q :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

@[simp] lemma chartInl_symm (z : ℂ) :
    (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ).symm z = Sum.inl (φ.symm z) := rfl

@[simp] lemma chartInr_symm (z : ℂ) :
    (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ).symm z = Sum.inr (φ'.symm z) := rfl

@[simp] lemma chartInl_target : (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ).target = φ.target := rfl

@[simp] lemma chartInr_target : (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ).target = φ'.target :=
  rfl

@[simp] lemma chartInl_source :
    (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ).source = Sum.inl '' φ.source := rfl

@[simp] lemma chartInr_source :
    (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ).source = Sum.inr '' φ'.source := rfl

lemma contMDiff_sumInl : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (Sum.inl : M → M ⊕ M') := ContMDiff.inl

/-- The inclusion of a summand has the identity as its differential. -/
lemma holChart_chartInl (h : HolChart k φ) :
    HolChart (k.sum k') (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) where
  smooth := by
    rintro _ ⟨y, hy, rfl⟩
    rw [contMDiffAt_inl_iff]
    exact (h.smooth y hy).congr_of_eventuallyEq (Eventually.of_forall fun q => chartInl_apply q)
  smooth_symm z hz := (ContMDiff.inl.contMDiffAt).comp z (h.smooth_symm z hz)
  holo := by
    rintro _ ⟨y, hy, rfl⟩ v
    have e := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ))
      (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) y
    have e0 : ((chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) ∘ Sum.inl : M → ℂ) = φ :=
      funext fun q => chartInl_apply q
    rw [e0] at e
    have e1 : dC (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (Sum.inl y) = dC φ y := e
    rw [e1]
    exact h.holo y hy v

lemma holChart_chartInr (h : HolChart k' φ') :
    HolChart (k.sum k') (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ) where
  smooth := by
    rintro _ ⟨y, hy, rfl⟩
    rw [contMDiffAt_inr_iff]
    exact (h.smooth y hy).congr_of_eventuallyEq (Eventually.of_forall fun q => chartInr_apply q)
  smooth_symm z hz := (ContMDiff.inr.contMDiffAt).comp z (h.smooth_symm z hz)
  holo := by
    rintro _ ⟨y, hy, rfl⟩ v
    have e := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ))
      (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ) y
    have e0 : ((chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ) ∘ Sum.inr : M' → ℂ) = φ' :=
      funext fun q => chartInr_apply q
    rw [e0] at e
    have e1 : dC (chartInr φ' : OpenPartialHomeomorph (M ⊕ M') ℂ) (Sum.inr y) = dC φ' y := e
    rw [e1]
    exact h.holo y hy v

/-- The connected components of a disjoint union. -/
lemma sum_connectedComponent_inl (q : M) :
    connectedComponent (Sum.inl q : M ⊕ M') = Sum.inl '' connectedComponent q := by
  refine Subset.antisymm ?_ (continuous_inl.image_connectedComponent_subset q)
  have h1 : connectedComponent (Sum.inl q : M ⊕ M') ⊆ range Sum.inl :=
    isClopen_range_inl.connectedComponent_subset ⟨q, rfl⟩
  have h2 : IsPreconnected ((Sum.inl : M → M ⊕ M') ⁻¹' connectedComponent (Sum.inl q)) :=
    (isPreconnected_connectedComponent).preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl h1
  intro p hp
  obtain ⟨p', rfl⟩ := h1 hp
  exact ⟨p', h2.subset_connectedComponent mem_connectedComponent hp, rfl⟩

lemma sum_connectedComponent_inr [PreconnectedSpace M'] (q : M') :
    connectedComponent (Sum.inr q : M ⊕ M') = range Sum.inr :=
  Subset.antisymm (isClopen_range_inr.connectedComponent_subset ⟨q, rfl⟩)
    ((isPreconnected_range continuous_inr).subset_connectedComponent ⟨q, rfl⟩)

end SumCharts

/-! ## 2. The coordinates of the sphere -/

/-- The coordinate `ζ` of the sphere, with values in `ℂ` off the point `∞`. -/
def zetaS : OpenPartialHomeomorph S2 ℂ := holChart 1 (by norm_num)

/-- The coordinate `1 / ζ`. -/
def etaS : OpenPartialHomeomorph S2 ℂ := holChart (-1) (by norm_num)

/-- The point `ζ = ∞`. -/
def inftyS : S2 := pt 2

/-- The point `ζ = 0`. -/
def zeroS : S2 := zetaS.symm 0

lemma holChart_zetaS : HolChart jStd zetaS :=
  ⟨fun _ hy => contMDiffAt_holChart _ _ hy, fun _ _ => (contMDiff_holChart_symm _ _).contMDiffAt,
    fun y hy v => (holChart_holo _ _ y hy).2 v⟩

lemma holChart_etaS : HolChart jStd etaS :=
  ⟨fun _ hy => contMDiffAt_holChart _ _ hy, fun _ _ => (contMDiff_holChart_symm _ _).contMDiffAt,
    fun y hy v => (holChart_holo _ _ y hy).2 v⟩

@[simp] lemma zetaS_target : zetaS.target = univ := rfl
@[simp] lemma etaS_target : etaS.target = univ := rfl

@[simp] lemma zetaS_symm_apply (z : ℂ) : zetaS (zetaS.symm z) = z := zetaS.right_inv (mem_univ _)
@[simp] lemma etaS_symm_apply (z : ℂ) : etaS (etaS.symm z) = z := etaS.right_inv (mem_univ _)

lemma S2_eq_inftyS {p : S2} (h : (p : E3) 2 = 1) : p = inftyS := by
  have h1 := S2_sq p
  rw [h] at h1
  have a : (p : E3) 0 = 0 := by nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
  have b : (p : E3) 1 = 0 := by nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
  ext i
  fin_cases i <;> simp [inftyS, pt, a, b, h]

lemma mem_zetaS_source {p : S2} : p ∈ zetaS.source ↔ p ≠ inftyS := by
  change (1 : ℝ) * (p : E3) 2 ≠ 1 ↔ _
  rw [one_mul]
  refine not_congr ⟨S2_eq_inftyS, ?_⟩
  rintro rfl
  simp [inftyS, pt]

lemma stereo_mul {p : S2} (h1 : p ∈ zetaS.source) (h2 : p ∈ etaS.source) : zetaS p * etaS p = 1 := by
  have a1 : (1 : ℝ) - 1 * (p : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have a2 : (1 : ℝ) - (-1) * (p : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have h3 := S2_sq p
  change stereoC 1 p * stereoC (-1) p = 1
  simp only [stereoC]
  generalize (p : E3) 0 = a at h3
  generalize (p : E3) 1 = b at h3
  generalize (p : E3) 2 = c at a1 a2 h3
  have h4 : ((a : ℂ)) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h3
    simpa using this
  have b1 : (1 - (c : ℂ)) ≠ 0 := by
    have : ((1 - 1 * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a1
    simpa using this
  have b2 : (1 + (c : ℂ)) ≠ 0 := by
    have : ((1 - (-1) * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 a2
    simpa using this
  have e1 : (((1 - 1 * c)⁻¹ : ℝ) : ℂ) = (1 - (c : ℂ))⁻¹ := by push_cast; rw [one_mul]
  have e2 : (((1 - (-1) * c)⁻¹ : ℝ) : ℂ) = (1 + (c : ℂ))⁻¹ := by
    push_cast; rw [neg_one_mul, sub_neg_eq_add]
  rw [e1, e2]
  have e3 : (a - ((1 : ℝ) : ℂ) * Complex.I * b) * (a - ((-1 : ℝ) : ℂ) * Complex.I * b) =
      (1 - (c : ℂ)) * (1 + c) := by
    push_cast
    linear_combination h4 - (b : ℂ) ^ 2 * Complex.I_sq
  calc _ = ((a - ((1 : ℝ) : ℂ) * Complex.I * b) * (a - ((-1 : ℝ) : ℂ) * Complex.I * b)) *
        ((1 - (c : ℂ))⁻¹ * (1 + (c : ℂ))⁻¹) := by ring
    _ = 1 := by rw [e3]; field_simp

lemma inftyS_mem_etaS : inftyS ∈ etaS.source := pt2_mem_holChart_neg_source

lemma etaS_inftyS : etaS inftyS = 0 := holChart_neg_pt2

lemma zeroS_mem_zetaS : zeroS ∈ zetaS.source := zetaS.map_target (mem_univ _)

@[simp] lemma zetaS_zeroS : zetaS zeroS = 0 := zetaS_symm_apply 0

lemma zeroS_ne_inftyS : zeroS ≠ inftyS := mem_zetaS_source.1 zeroS_mem_zetaS

lemma zeroS_notMem_etaS : zeroS ∉ etaS.source := fun h => by
  have := stereo_mul zeroS_mem_zetaS h
  rw [zetaS_zeroS, zero_mul] at this
  exact zero_ne_one this

lemma mem_etaS_source {p : S2} : p ∈ etaS.source ↔ p ≠ zeroS := by
  refine ⟨fun h h0 => zeroS_notMem_etaS (h0 ▸ h), fun h => ?_⟩
  by_contra h1
  have h2 : (-1 : ℝ) * (p : E3) 2 = 1 := by
    have : ¬ ((-1 : ℝ) * (p : E3) 2 ≠ 1) := h1
    exact not_not.1 this
  have h3 : ¬ ((-1 : ℝ) * (zeroS : E3) 2 ≠ 1) := zeroS_notMem_etaS
  have h4 : ∀ q : S2, (-1 : ℝ) * (q : E3) 2 = 1 → q = -inftyS := fun q hq => by
    have h5 := S2_sq q
    have h6 : (q : E3) 2 = -1 := by linarith
    rw [h6] at h5
    have a : (q : E3) 0 = 0 := by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)]
    have b : (q : E3) 1 = 0 := by nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1)]
    ext i
    fin_cases i <;> simp [inftyS, pt, a, b, h6]
  exact h ((h4 p h2).trans (h4 _ (not_not.1 h3)).symm)

lemma zetaS_ne_zero {p : S2} (h : p ∈ zetaS.source) (h0 : p ≠ zeroS) : zetaS p ≠ 0 := fun h1 => by
  have := stereo_mul h (mem_etaS_source.2 h0)
  rw [h1, zero_mul] at this
  exact zero_ne_one this

lemma etaS_eq_inv {p : S2} (h : p ∈ zetaS.source) (h0 : p ≠ zeroS) : etaS p = (zetaS p)⁻¹ :=
  eq_inv_of_mul_eq_one_right (stereo_mul h (mem_etaS_source.2 h0))

/-! ## 3. A sphere attached at a point -/

section Attach

variable {m : ℕ} (X : NodalSurface m) (x : X.S)

/-- The points of `S` in `S ⊔ S²`: the point `x` is replaced by the point `0` of the sphere. -/
def attachPt (q : X.S) : X.S ⊕ S2 := open Classical in if q = x then Sum.inr zeroS else Sum.inl q

/-- The map `S ⊔ S² → S` which collapses the sphere to `x`. -/
def collapse : X.S ⊕ S2 → X.S := Sum.elim id fun _ => x

variable {X}

@[simp] lemma attachPt_self : attachPt X x x = Sum.inr zeroS := if_pos rfl

variable {x} in
lemma attachPt_of_ne {q : X.S} (h : q ≠ x) : attachPt X x q = Sum.inl q := if_neg h

@[simp] lemma collapse_attachPt (q : X.S) : collapse X x (attachPt X x q) = q := by
  by_cases h : q = x
  · rw [h, attachPt_self]; rfl
  · rw [attachPt_of_ne h]; rfl

lemma attachPt_injective : Injective (attachPt X x) := fun p q h => by
  rw [← collapse_attachPt x p, h, collapse_attachPt]

lemma attachPt_ne_inl (q : X.S) : attachPt X x q ≠ Sum.inl x := by
  by_cases h : q = x
  · rw [h, attachPt_self]; exact Sum.inr_ne_inl
  · rw [attachPt_of_ne h]; exact fun h1 => h (Sum.inl_injective h1)

lemma attachPt_ne_infty (q : X.S) : attachPt X x q ≠ Sum.inr inftyS := by
  by_cases h : q = x
  · rw [h, attachPt_self]; exact fun h1 => zeroS_ne_inftyS (Sum.inr_injective h1)
  · rw [attachPt_of_ne h]; exact Sum.inl_ne_inr

variable (X)

/-- The new nodal pair `{x, ∞}`. -/
def newNode : Sym2 (X.S ⊕ S2) := s(Sum.inl x, Sum.inr inftyS)

/-- The nodal pairs after a sphere is attached. -/
def attachNodes : Set (Sym2 (X.S ⊕ S2)) := insert (newNode X x) (Sym2.map (attachPt X x) '' X.nodes)

variable {X}

lemma attachPt_notMem_newNode (q : X.S) : attachPt X x q ∉ newNode X x := fun h => by
  rcases Sym2.mem_iff.1 h with h | h
  exacts [attachPt_ne_inl x q h, attachPt_ne_infty x q h]

/-- **Connectedness**: a clopen set of the quotient contains `x`, `∞`, `0` or none of them. -/
lemma attach_connected :
    ConnectedSpace (Quot fun a b : X.S ⊕ S2 => s(a, b) ∈ attachNodes X x) := by
  set R : X.S ⊕ S2 → X.S ⊕ S2 → Prop := fun a b => s(a, b) ∈ attachNodes X x with hR
  set R₀ : X.S → X.S → Prop := fun a b => s(a, b) ∈ X.nodes with hR₀
  have hc : ConnectedSpace (Quot R₀) := X.connected
  have key : ∀ U : Set (Quot R), IsClopen U → Quot.mk R (Sum.inl x) ∈ U → U = univ := fun U hU hx => by
    have hπ : Continuous (Quot.mk R) := continuous_quot_mk
    -- the sphere
    have hS : ∀ p : S2, Quot.mk R (Sum.inr p) ∈ U := fun p => by
      have h1 : IsClopen ((fun p : S2 => Quot.mk R (Sum.inr p)) ⁻¹' U) :=
        hU.preimage (hπ.comp continuous_inr)
      have h2 : inftyS ∈ (fun p : S2 => Quot.mk R (Sum.inr p)) ⁻¹' U := by
        have : Quot.mk R (Sum.inl x) = Quot.mk R (Sum.inr inftyS) := Quot.sound (Or.inl rfl)
        rw [mem_preimage, ← this]; exact hx
      have h3 := h1.eq_univ ⟨_, h2⟩
      have : p ∈ (fun p : S2 => Quot.mk R (Sum.inr p)) ⁻¹' U := by rw [h3]; trivial
      exact this
    -- the points of `S`
    have hat : ∀ q, Quot.mk R (attachPt X x q) ∈ U ↔ Quot.mk R (Sum.inl q) ∈ U := fun q => by
      by_cases h : q = x
      · rw [h, attachPt_self]; exact ⟨fun _ => hx, fun _ => hS _⟩
      · rw [attachPt_of_ne h]
    have hresp : ∀ a b, R₀ a b → (Quot.mk R (Sum.inl a) ∈ U) = (Quot.mk R (Sum.inl b) ∈ U) :=
      fun a b hab => by
        have : Quot.mk R (attachPt X x a) = Quot.mk R (attachPt X x b) :=
          Quot.sound (Or.inr ⟨s(a, b), hab, rfl⟩)
        rw [← hat a, ← hat b, this]
    set V : Set (Quot R₀) := {z | Quot.lift (fun a => Quot.mk R (Sum.inl a) ∈ U) hresp z} with hV
    have hVc : IsClopen V := by
      have h1 : IsClopen ((fun a : X.S => Quot.mk R (Sum.inl a)) ⁻¹' U) :=
        hU.preimage (hπ.comp continuous_inl)
      have hq : Topology.IsQuotientMap (Quot.mk R₀) := isQuotientMap_quot_mk
      exact ⟨hq.isClosed_preimage.1 h1.1, hq.isOpen_preimage.1 h1.2⟩
    have hVu := hVc.eq_univ ⟨Quot.mk R₀ x, hx⟩
    refine eq_univ_of_forall fun z => ?_
    induction z using Quot.ind with
    | mk p =>
      rcases p with a | p
      · have : Quot.mk R₀ a ∈ V := by rw [hVu]; trivial
        exact this
      · exact hS p
  have hpre : PreconnectedSpace (Quot R) := preconnectedSpace_iff_clopen.2 fun U hU => by
    by_cases h : Quot.mk R (Sum.inl x) ∈ U
    · exact Or.inr (key U hU h)
    · exact Or.inl (compl_univ_iff.1 (key Uᶜ hU.compl h))
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨Quot.mk R (Sum.inl x)⟩ }

variable (X)

/-- **The noded surface `S ⊔ S²` with the new nodal pair `{x, ∞}`.** If `x` is a marked or a nodal point,
its place is taken by the point `0` of the sphere. -/
def attach : NodalSurface m where
  S := X.S ⊕ S2
  j := X.j.sum jStd
  marked := ⟨fun i => attachPt X x (X.marked i), (attachPt_injective x).comp X.marked.injective⟩
  nodes := attachNodes X x
  finite_nodes := (X.finite_nodes.image _).insert _
  not_diag := by
    rintro p (rfl | ⟨e, he, rfl⟩)
    · rw [newNode, Sym2.mk_isDiag_iff]; exact Sum.inl_ne_inr
    · exact fun h => X.not_diag e he ((Sym2.isDiag_map (attachPt_injective x)).1 h)
  disjoint := by
    rintro p (rfl | ⟨e, he, rfl⟩) q (rfl | ⟨e', he', rfl⟩) z hz hz'
    · rfl
    · obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hz'
      exact absurd hz (attachPt_notMem_newNode x a)
    · obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hz
      exact absurd hz' (attachPt_notMem_newNode x a)
    · obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hz
      obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 hz'
      rw [attachPt_injective x hab] at hb
      rw [X.disjoint e he e' he' a ha hb]
  marked_not_nodal := by
    rintro i p (rfl | ⟨e, he, rfl⟩) h
    · exact attachPt_notMem_newNode x _ h
    · obtain ⟨a, ha, hab⟩ := Sym2.mem_map.1 h
      rw [attachPt_injective x hab] at ha
      exact X.marked_not_nodal i e he ha
  connected := attach_connected x

variable {X}

lemma attach_marked (i : Fin m) : (attach X x).marked i = attachPt X x (X.marked i) := rfl

lemma mem_nodalPts_attach {p : X.S ⊕ S2} : p ∈ nodalPts (attach X x) ↔
    p = Sum.inl x ∨ p = Sum.inr inftyS ∨ ∃ q ∈ nodalPts X, p = attachPt X x q := by
  constructor
  · rintro ⟨e, rfl | ⟨e, he, rfl⟩, h⟩
    · rcases Sym2.mem_iff.1 h with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 h
      exact Or.inr (Or.inr ⟨a, ⟨e, he, ha⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨q, ⟨e, he, hq⟩, rfl⟩)
    · exact ⟨_, Or.inl rfl, Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Or.inl rfl, Sym2.mem_mk_right _ _⟩
    · exact ⟨_, Or.inr ⟨e, he, rfl⟩, Sym2.mem_map.2 ⟨q, hq, rfl⟩⟩

variable (X) in
/-- The nodal point `x ∈ S` of the new pair. -/
def nodeBase : nodalPts (attach X x) := ⟨Sum.inl x, (mem_nodalPts_attach x).2 (Or.inl rfl)⟩

variable (X) in
/-- The nodal point `∞ ∈ S²` of the new pair. -/
def nodeInfty : nodalPts (attach X x) := ⟨Sum.inr inftyS, (mem_nodalPts_attach x).2 (Or.inr (Or.inl rfl))⟩

/-- The nodal points which come from `X`. -/
def nodeOld (y : nodalPts X) : nodalPts (attach X x) :=
  ⟨attachPt X x y.1, (mem_nodalPts_attach x).2 (Or.inr (Or.inr ⟨y.1, y.2, rfl⟩))⟩

lemma nodal_cases (ξ : nodalPts (attach X x)) :
    ξ = nodeBase X x ∨ ξ = nodeInfty X x ∨ ∃ y, ξ = nodeOld x y := by
  rcases (mem_nodalPts_attach x).1 ξ.2 with h | h | ⟨q, hq, h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr ⟨⟨q, hq⟩, Subtype.ext h⟩)

lemma partner_nodeBase : partner (nodeBase X x) = nodeInfty X x :=
  (mem_nodes_iff.1 (show s((nodeBase X x).1, (nodeInfty X x).1) ∈ (attach X x).nodes from
    Or.inl rfl)).symm

lemma partner_nodeInfty : partner (nodeInfty X x) = nodeBase X x := by
  rw [← partner_nodeBase, partner_partner]

lemma partner_nodeOld (y : nodalPts X) : partner (nodeOld x y) = nodeOld x (partner y) :=
  (mem_nodes_iff.1 (show s((nodeOld x y).1, (nodeOld x (partner y)).1) ∈ (attach X x).nodes from
    Or.inr ⟨_, pair_mem y, rfl⟩)).symm

lemma nodeOld_injective : Injective (nodeOld (X := X) x) := fun _ _ h =>
  Subtype.ext (attachPt_injective x (congrArg Subtype.val h))

lemma nodeOld_ne_base (y : nodalPts X) : nodeOld x y ≠ nodeBase X x := fun h =>
  attachPt_ne_inl x _ (congrArg Subtype.val h)

lemma nodeOld_ne_infty (y : nodalPts X) : nodeOld x y ≠ nodeInfty X x := fun h =>
  attachPt_ne_infty x _ (congrArg Subtype.val h)

lemma nodeBase_ne_infty : nodeBase X x ≠ nodeInfty X x := fun h =>
  Sum.inl_ne_inr (congrArg Subtype.val h)

/-! ### The plumbing parameters -/

open Classical in
/-- The plumbing parameter of a pair of points of `S`, `0` if it is not a nodal pair. -/
def parOn (c : PlumbingPar X) (e : Sym2 X.S) : ℂ := if h : e ∈ X.nodes then c.1 ⟨e, h⟩ else 0

lemma parOn_node (c : PlumbingPar X) (y : nodalPts X) : parOn c s(y.1, (partner y).1) = c.at' y := by
  rw [parOn, dif_pos (pair_mem y)]
  exact (c.at_eq (pair_mem y)).symm

/-- The parameter of the nodal pair of `x`, `0` if `x` is not nodal. -/
def parAt (c : PlumbingPar X) : ℂ := open Classical in
  if h : x ∈ nodalPts X then c.at' ⟨x, h⟩ else 0

lemma parAt_of_eq (c : PlumbingPar X) {y : nodalPts X} (h : y.1 = x) : parAt x c = c.at' y := by
  subst h; exact dif_pos y.2

lemma norm_parAt_lt (c : PlumbingPar X) : ‖parAt x c‖ < 1 := by
  rw [parAt]; split_ifs
  · exact c.norm_lt _
  · simp

/-- A factor `l ≥ 2`; the coordinate at the point `0` of the sphere will be `l ζ`. -/
abbrev SphereScale : Type := {l : ℝ // 2 ≤ l}

lemma SphereScale.pos (l : SphereScale) : 0 < l.1 := by have := l.2; linarith

lemma SphereScale.ne_zero (l : SphereScale) : (l.1 : ℂ) ≠ 0 := by exact_mod_cast l.pos.ne'

lemma SphereScale.norm_mul (l : SphereScale) (z : ℂ) : ‖(l.1 : ℂ) * z‖ = l.1 * ‖z‖ := by
  rw [_root_.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l.pos]

/-- The parameters after a sphere is attached, on pairs of points. -/
def attachFun (l : SphereScale) (c : PlumbingPar X) (r : ℝ) (e : Sym2 (X.S ⊕ S2)) : ℂ := open Classical in
  if e = newNode X x then 2 * r else
    if Sum.inr zeroS ∈ e then l.1 * parAt x c / r else parOn c (Sym2.map (collapse X x) e)

lemma norm_attachFun_lt (l : SphereScale) (c : PlumbingPar X) {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2)
    (hc : l.1 * ‖parAt x c‖ < r) (e : Sym2 (X.S ⊕ S2)) : ‖attachFun x l c r e‖ < 1 := by
  rw [attachFun]
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_ofNat]; linarith
  · rw [norm_div, l.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    exact hc
  · rw [parOn]; split_ifs
    · exact c.2 _
    · simp

/-- **The parameters after a sphere is attached** with scale `r`: `2 r` at the new pair, `l c / r` at the
pair of `x`, and unchanged at the other pairs. -/
def attachPar (l : SphereScale) (c : PlumbingPar X) (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hc : l.1 * ‖parAt x c‖ < r) : PlumbingPar (attach X x) :=
  ⟨fun e => attachFun x l c r e.1, fun e => norm_attachFun_lt x l c hr hr2 hc e.1⟩

variable {l : SphereScale} {c : PlumbingPar X} {r : ℝ} {hr : 0 < r} {hr2 : r < 1 / 2} {hc : l.1 * ‖parAt x c‖ < r}

lemma attachPar_base : (attachPar x l c r hr hr2 hc).at' (nodeBase X x) = 2 * r := by
  rw [PlumbingPar.at_eq _ (show s((nodeBase X x).1, (nodeInfty X x).1) ∈ (attach X x).nodes from
    Or.inl rfl)]
  exact if_pos rfl

lemma attachPar_infty : (attachPar x l c r hr hr2 hc).at' (nodeInfty X x) = 2 * r := by
  rw [← partner_nodeBase, PlumbingPar.at_partner, attachPar_base]

lemma attachPar_old_aux (y : nodalPts X) :
    ((attachPar x l c r hr hr2 hc).at' (nodeOld x y) = l.1 * c.at' y / r ∧ (y.1 = x ∨ (partner y).1 = x)) ∨
      ((attachPar x l c r hr hr2 hc).at' (nodeOld x y) = c.at' y ∧ ¬ (y.1 = x ∨ (partner y).1 = x)) := by
  classical
  have hmem : s((nodeOld x y).1, (nodeOld x (partner y)).1) ∈ (attach X x).nodes :=
    Or.inr ⟨_, pair_mem y, rfl⟩
  rw [PlumbingPar.at_eq _ hmem]
  set e : Sym2 (X.S ⊕ S2) := s(attachPt X x y.1, attachPt X x (partner y).1) with he
  have h1 : e ≠ newNode X x := fun h =>
    attachPt_notMem_newNode x y.1 (h ▸ Sym2.mem_mk_left _ _)
  have h2 : (Sum.inr zeroS ∈ e) ↔ (y.1 = x ∨ (partner y).1 = x) := by
    rw [he, Sym2.mem_iff]
    refine or_congr ⟨fun h => attachPt_injective x ?_, fun h => ?_⟩
      ⟨fun h => attachPt_injective x ?_, fun h => ?_⟩
    · rw [attachPt_self]; exact h.symm
    · rw [h, attachPt_self]
    · rw [attachPt_self]; exact h.symm
    · rw [h, attachPt_self]
  have h3 : (attachPar x l c r hr hr2 hc).1 ⟨_, hmem⟩ = attachFun x l c r e := rfl
  rw [h3, attachFun, if_neg h1]
  by_cases h : y.1 = x ∨ (partner y).1 = x
  · refine Or.inl ⟨?_, h⟩
    rw [if_pos (h2.2 h)]
    rcases h with h | h
    · rw [parAt_of_eq x c h]
    · rw [parAt_of_eq x c h, PlumbingPar.at_partner]
  · refine Or.inr ⟨?_, h⟩
    rw [if_neg (mt h2.1 h), he, Sym2.map_mk, collapse_attachPt, collapse_attachPt, parOn_node]

lemma attachPar_old_of (y : nodalPts X) (h : y.1 = x ∨ (partner y).1 = x) :
    (attachPar x l c r hr hr2 hc).at' (nodeOld x y) = l.1 * c.at' y / r :=
  (attachPar_old_aux x y).elim (fun h => h.1) fun h' => absurd h h'.2

lemma attachPar_old_of_not (y : nodalPts X) (h : ¬ (y.1 = x ∨ (partner y).1 = x)) :
    (attachPar x l c r hr hr2 hc).at' (nodeOld x y) = c.at' y :=
  (attachPar_old_aux x y).elim (fun h' => absurd h'.2 h) fun h => h.1

end Attach

/-! ## 4. The small disk structure -/

section Disks

variable {m : ℕ} {X : NodalSurface m}

/-- The coordinate `l φ`. -/
def scl {M : Type} [TopologicalSpace M] (l : SphereScale) (φ : OpenPartialHomeomorph M ℂ) :
    OpenPartialHomeomorph M ℂ :=
  φ.trans (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero).toOpenPartialHomeomorph

/-- The factor `2`. -/
def twoScale : SphereScale := ⟨2, le_rfl⟩

section Scl

variable {M : Type} [TopologicalSpace M] {φ : OpenPartialHomeomorph M ℂ} {l : SphereScale}

@[simp] lemma scl_apply (p : M) : scl l φ p = l.1 * φ p := rfl

@[simp] lemma scl_source : (scl l φ).source = φ.source := by simp [scl]

lemma scl_two_apply (p : M) : scl twoScale φ p = 2 * φ p := by
  rw [scl_apply]; norm_num [twoScale]

lemma scl_symm (z : ℂ) : (scl l φ).symm z = φ.symm (z / l.1) := by
  change φ.symm ((Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero).symm z) = _
  congr 1
  rw [Homeomorph.symm_apply_eq]
  exact (mul_div_cancel₀ z l.ne_zero).symm

lemma scl_target (h : φ.target = univ) : (scl l φ).target = univ := by
  rw [scl, OpenPartialHomeomorph.trans_target, h]; simp

end Scl

lemma holChart_scl {φ : OpenPartialHomeomorph S2 ℂ} (h : HolChart jStd φ) (l : SphereScale) :
    HolChart jStd (scl l φ) := by
  have h1 : ContDiff ℝ ∞ (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => (l.1 : ℂ) * z)
  have h2 : ContDiff ℝ ∞ (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero).symm :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => (l.1 : ℂ)⁻¹ * z)
  have h3 := holChart_trans (X := sphere3) (k := jStd) h.smoothChart
    (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero) h1 h2 fun z hz v => by
      have hd : ∀ v, fderiv ℝ (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero) z v = l.1 * v := fun v => by
        have h2 : HasFDerivAt (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero)
            ((ContinuousLinearMap.mul ℝ ℂ) l.1) z := ((ContinuousLinearMap.mul ℝ ℂ) l.1).hasFDerivAt
        rw [h2.fderiv]; rfl
      have hr : readE φ jStd.J z v = Complex.I * v := by
        rw [readE_of_holChart h hz, nodeBel_Jc_apply]
      rw [hd, hd]
      exact (congrArg ((l.1 : ℂ) * ·) hr).trans (by ring)
  exact ⟨h3.smooth, h3.smooth_symm, h3.holo⟩

/-- **The coordinate at a point where a sphere is attached**: a holomorphic chart `ψ` centred at `x` whose
closed unit disc is disjoint from the other discs and contains no other marked point; at a nodal point
it is the coordinate of the small disk structure. -/
structure AttachDisk (𝒟 : SmallDiskStructure X) (x : X.S) (ψ : OpenPartialHomeomorph X.S ℂ) :
    Prop where
  hol : P1soHolChart X ψ
  mem : x ∈ ψ.source
  zero : ψ x = 0
  target : closedBall 0 1 ⊆ ψ.target
  nodal : ∀ y : nodalPts X, y.1 = x → 𝒟.chart y = ψ
  disjoint : ∀ y : nodalPts X, y.1 ≠ x → Disjoint (𝒟.cdisk y 1) (ψ.symm '' closedBall 0 1)
  marked : ∀ i, X.marked i ≠ x → X.marked i ∉ ψ.symm '' closedBall 0 1

variable (𝒟 : SmallDiskStructure X) (x : X.S) (ψ : OpenPartialHomeomorph X.S ℂ) (l : SphereScale)

/-- The coordinates at the nodal points after a sphere is attached. -/
def attachChart : X.S ⊕ S2 → OpenPartialHomeomorph (X.S ⊕ S2) ℂ
  | Sum.inl q => open Classical in
      if h : q ∈ nodalPts X ∧ q ≠ x then chartInl (𝒟.chart ⟨q, h.1⟩) else chartInl ψ
  | Sum.inr p => open Classical in if p = inftyS then chartInr (scl twoScale etaS) else
      chartInr (scl l zetaS)

lemma attachChart_base : attachChart 𝒟 x ψ l (nodeBase X x).1 = chartInl ψ :=
  dif_neg fun h => h.2 rfl

lemma attachChart_infty : attachChart 𝒟 x ψ l (nodeInfty X x).1 = chartInr (scl twoScale etaS) := if_pos rfl

lemma attachChart_old_ne {y : nodalPts X} (h : y.1 ≠ x) :
    attachChart 𝒟 x ψ l (nodeOld x y).1 = chartInl (𝒟.chart y) := by
  have : (nodeOld x y).1 = Sum.inl y.1 := attachPt_of_ne h
  rw [this]
  exact dif_pos ⟨y.2, h⟩

lemma attachChart_old_eq {y : nodalPts X} (h : y.1 = x) :
    attachChart 𝒟 x ψ l (nodeOld x y).1 = chartInr (scl l zetaS) := by
  have : (nodeOld x y).1 = Sum.inr zeroS := by
    change attachPt X x y.1 = _; rw [h, attachPt_self]
  rw [this]
  exact if_neg zeroS_ne_inftyS

variable {𝒟 x ψ l}

lemma AttachDisk.norm_image (h : AttachDisk 𝒟 x ψ) {q : X.S} :
    q ∈ ψ.symm '' closedBall 0 1 ↔ q ∈ ψ.source ∧ ‖ψ q‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ψ.map_target (h.target hz), by rw [ψ.right_inv (h.target hz)]; simpa using hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ψ q, by simpa using h2, ψ.left_inv h1⟩

lemma mem_image_chartInl {φ : OpenPartialHomeomorph X.S ℂ} (hφ : closedBall 0 1 ⊆ φ.target)
    {a : X.S ⊕ S2} : a ∈ (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ).symm '' closedBall 0 1 ↔
      ∃ q, a = Sum.inl q ∧ q ∈ φ.source ∧ ‖φ q‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨φ.symm z, rfl, φ.map_target (hφ hz), by rw [φ.right_inv (hφ hz)]; simpa using hz⟩
  · rintro ⟨q, rfl, h1, h2⟩
    exact ⟨φ q, by simpa using h2, by rw [chartInl_symm, φ.left_inv h1]⟩

lemma mem_image_chartInr {φ : OpenPartialHomeomorph S2 ℂ} (hφ : φ.target = univ)
    {a : X.S ⊕ S2} :
    a ∈ (chartInr (scl l φ) : OpenPartialHomeomorph (X.S ⊕ S2) ℂ).symm '' closedBall 0 1 ↔
      ∃ p, a = Sum.inr p ∧ p ∈ φ.source ∧ l.1 * ‖φ p‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : z / l.1 ∈ φ.target := by rw [hφ]; trivial
    refine ⟨φ.symm (z / l.1), by rw [chartInr_symm, scl_symm], φ.map_target h1, ?_⟩
    rw [φ.right_inv h1, ← l.norm_mul, mul_div_cancel₀ _ l.ne_zero]
    simpa using hz
  · rintro ⟨p, rfl, h1, h2⟩
    refine ⟨l.1 * φ p, by rw [mem_closedBall_zero_iff, l.norm_mul]; exact h2, ?_⟩
    rw [chartInr_symm, scl_symm, mul_div_cancel_left₀ _ l.ne_zero, φ.left_inv h1]

lemma norm_zeta_mul_eta {p : S2} (h1 : p ∈ zetaS.source) (h2 : p ∈ etaS.source) :
    ‖zetaS p‖ * ‖etaS p‖ = 1 := by rw [← norm_mul, stereo_mul h1 h2, norm_one]

variable (𝒟 l) in
/-- **The small disk structure of the surface with an attached sphere**: `ψ` at `x`, `2 / ζ` at `∞`, and
`l ζ` at `0` in place of the coordinate at `x`, if `x` is a nodal point. -/
def attachDisks (h : AttachDisk 𝒟 x ψ) : SmallDiskStructure (attach X x) where
  chart ξ := attachChart 𝒟 x ψ l ξ.1
  hol ξ := by
    have key : HolChart (X.j.sum jStd) (attachChart 𝒟 x ψ l ξ.1) := by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachChart_base]
        exact holChart_chartInl ⟨h.hol.smooth, h.hol.smooth_symm, h.hol.holo⟩
      · rw [attachChart_infty]; exact holChart_chartInr (holChart_scl holChart_etaS _)
      · by_cases hy : y.1 = x
        · rw [attachChart_old_eq _ _ _ _ hy]; exact holChart_chartInr (holChart_scl holChart_zetaS _)
        · rw [attachChart_old_ne _ _ _ _ hy]
          exact holChart_chartInl ⟨(𝒟.hol y).smooth, (𝒟.hol y).smooth_symm, (𝒟.hol y).holo⟩
    exact ⟨key.smooth, key.smooth_symm, key.holo⟩
  mem ξ := by
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [attachChart_base]; exact ⟨x, h.mem, rfl⟩
    · rw [attachChart_infty]; exact ⟨inftyS, by rw [scl_source]; exact inftyS_mem_etaS, rfl⟩
    · by_cases hy : y.1 = x
      · rw [attachChart_old_eq _ _ _ _ hy]
        refine ⟨zeroS, by rw [scl_source]; exact zeroS_mem_zetaS, ?_⟩
        change _ = attachPt X x y.1; rw [hy, attachPt_self]
      · rw [attachChart_old_ne _ _ _ _ hy]
        exact ⟨y.1, 𝒟.mem y, (attachPt_of_ne hy).symm⟩
  zero ξ := by
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [attachChart_base]; exact (chartInl_apply x).trans h.zero
    · rw [attachChart_infty]
      exact (chartInr_apply inftyS).trans (by rw [scl_apply, etaS_inftyS, mul_zero])
    · by_cases hy : y.1 = x
      · rw [attachChart_old_eq _ _ _ _ hy]
        have : (nodeOld x y).1 = Sum.inr zeroS := by
          change attachPt X x y.1 = _; rw [hy, attachPt_self]
        rw [this]
        exact (chartInr_apply zeroS).trans (by rw [scl_apply, zetaS_zeroS, mul_zero])
      · rw [attachChart_old_ne _ _ _ _ hy]
        have : (nodeOld x y).1 = Sum.inl y.1 := attachPt_of_ne hy
        rw [this]
        exact (chartInl_apply y.1).trans (𝒟.zero y)
  target ξ := by
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [attachChart_base]; exact h.target
    · rw [attachChart_infty, chartInr_target, scl_target etaS_target]; exact subset_univ _
    · by_cases hy : y.1 = x
      · rw [attachChart_old_eq _ _ _ _ hy, chartInr_target, scl_target zetaS_target]
        exact subset_univ _
      · rw [attachChart_old_ne _ _ _ _ hy]; exact 𝒟.target y
  disjoint := by
    have hd : ∀ y y' : nodalPts X, ∀ q, y.1 ≠ x → (q ∈ (𝒟.chart y).source ∧ ‖𝒟.chart y q‖ ≤ 1) →
        (q ∈ (𝒟.chart y').source ∧ ‖𝒟.chart y' q‖ ≤ 1) → y = y' :=
      fun y y' q _ a b => SmallDiskStructure.eq_of_mem a b
    have hd' : ∀ y : nodalPts X, ∀ q, y.1 ≠ x → (q ∈ (𝒟.chart y).source ∧ ‖𝒟.chart y q‖ ≤ 1) →
        (q ∈ ψ.source ∧ ‖ψ q‖ ≤ 1) → False := fun y q hy a b =>
      disjoint_left.1 (h.disjoint y hy) a (h.norm_image.2 b)
    have hd2 : ∀ p : S2, p ∈ etaS.source ∧ twoScale.1 * ‖etaS p‖ ≤ 1 → p ∈ zetaS.source ∧ l.1 * ‖zetaS p‖ ≤ 1 →
        False := fun p a b => by
      have := norm_zeta_mul_eta b.1 a.1
      have h2 := l.2
      have h3 : twoScale.1 = 2 := rfl
      have h4 : 2 * ‖etaS p‖ ≤ 1 := by rw [← h3]; exact a.2
      have h5 : 2 * ‖zetaS p‖ ≤ 1 := by nlinarith [norm_nonneg (zetaS p), b.2]
      nlinarith [norm_nonneg (zetaS p), norm_nonneg (etaS p)]
    -- the discs, described on the two summands
    have hl : ∀ (ξ : nodalPts (attach X x)) q,
        (Sum.inl q : X.S ⊕ S2) ∈ (attachChart 𝒟 x ψ l ξ.1).symm '' closedBall 0 1 →
        (ξ = nodeBase X x ∧ (q ∈ ψ.source ∧ ‖ψ q‖ ≤ 1)) ∨
          ∃ y : nodalPts X, ξ = nodeOld x y ∧ y.1 ≠ x ∧ (q ∈ (𝒟.chart y).source ∧ ‖𝒟.chart y q‖ ≤ 1) :=
      fun ξ q hq => by
        rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
        · rw [attachChart_base, mem_image_chartInl h.target] at hq
          obtain ⟨q', e, h1⟩ := hq
          cases Sum.inl_injective e
          exact Or.inl ⟨rfl, h1⟩
        · rw [attachChart_infty, mem_image_chartInr etaS_target] at hq
          obtain ⟨p, e, -⟩ := hq
          exact absurd e Sum.inl_ne_inr
        · by_cases hy : y.1 = x
          · rw [attachChart_old_eq _ _ _ _ hy, mem_image_chartInr zetaS_target] at hq
            obtain ⟨p, e, -⟩ := hq
            exact absurd e Sum.inl_ne_inr
          · rw [attachChart_old_ne _ _ _ _ hy, mem_image_chartInl (𝒟.target y)] at hq
            obtain ⟨q', e, h1⟩ := hq
            cases Sum.inl_injective e
            exact Or.inr ⟨y, rfl, hy, h1⟩
    have hr : ∀ (ξ : nodalPts (attach X x)) p,
        (Sum.inr p : X.S ⊕ S2) ∈ (attachChart 𝒟 x ψ l ξ.1).symm '' closedBall 0 1 →
        (ξ = nodeInfty X x ∧ (p ∈ etaS.source ∧ twoScale.1 * ‖etaS p‖ ≤ 1)) ∨
          ∃ y : nodalPts X, ξ = nodeOld x y ∧ y.1 = x ∧ (p ∈ zetaS.source ∧ l.1 * ‖zetaS p‖ ≤ 1) :=
      fun ξ p hp => by
        rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
        · rw [attachChart_base, mem_image_chartInl h.target] at hp
          obtain ⟨q', e, h1⟩ := hp
          exact absurd e Sum.inr_ne_inl
        · rw [attachChart_infty, mem_image_chartInr etaS_target] at hp
          obtain ⟨p', e, h1⟩ := hp
          cases Sum.inr_injective e
          exact Or.inl ⟨rfl, h1⟩
        · by_cases hy : y.1 = x
          · rw [attachChart_old_eq _ _ _ _ hy, mem_image_chartInr zetaS_target] at hp
            obtain ⟨p', e, h1⟩ := hp
            cases Sum.inr_injective e
            exact Or.inr ⟨y, rfl, hy, h1⟩
          · rw [attachChart_old_ne _ _ _ _ hy, mem_image_chartInl (𝒟.target y)] at hp
            obtain ⟨q', e, h1⟩ := hp
            exact absurd e Sum.inr_ne_inl
    intro ξ ξ' hne
    refine disjoint_left.2 fun a ha ha' => hne ?_
    rcases a with q | p
    · rcases hl ξ q ha with ⟨rfl, a1⟩ | ⟨y, rfl, hy, a1⟩ <;>
        rcases hl ξ' q ha' with ⟨rfl, b1⟩ | ⟨y', rfl, hy', b1⟩
      · rfl
      · exact (hd' y' q hy' b1 a1).elim
      · exact (hd' y q hy a1 b1).elim
      · rw [hd y y' q hy a1 b1]
    · rcases hr ξ p ha with ⟨rfl, a1⟩ | ⟨y, rfl, hy, a1⟩ <;>
        rcases hr ξ' p ha' with ⟨rfl, b1⟩ | ⟨y', rfl, hy', b1⟩
      · rfl
      · exact (hd2 p a1 b1).elim
      · exact (hd2 p b1 a1).elim
      · rw [Subtype.ext (hy.trans hy'.symm)]
  marked := by
    intro ξ i hi
    have hi' : attachPt X x (X.marked i) ∈ (attachChart 𝒟 x ψ l ξ.1).symm '' closedBall 0 1 := hi
    by_cases hx : X.marked i = x
    · have hxn : ∀ y : nodalPts X, y.1 ≠ x := fun y hy =>
        marked_not_mem_nodalPts i (by rw [hx, ← hy]; exact y.2)
      rw [hx, attachPt_self] at hi'
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachChart_base, mem_image_chartInl h.target] at hi'
        obtain ⟨q, e, -⟩ := hi'; exact Sum.inr_ne_inl e
      · rw [attachChart_infty, mem_image_chartInr etaS_target] at hi'
        obtain ⟨p, e, h1, -⟩ := hi'
        cases Sum.inr_injective e
        exact zeroS_notMem_etaS h1
      · rw [attachChart_old_ne _ _ _ _ (hxn y), mem_image_chartInl (𝒟.target y)] at hi'
        obtain ⟨q, e, -⟩ := hi'; exact Sum.inr_ne_inl e
    · rw [attachPt_of_ne hx] at hi'
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachChart_base, mem_image_chartInl h.target] at hi'
        obtain ⟨q, e, h1⟩ := hi'
        cases Sum.inl_injective e
        exact h.marked i hx (h.norm_image.2 h1)
      · rw [attachChart_infty, mem_image_chartInr etaS_target] at hi'
        obtain ⟨p, e, -⟩ := hi'; exact Sum.inl_ne_inr e
      · by_cases hy : y.1 = x
        · rw [attachChart_old_eq _ _ _ _ hy, mem_image_chartInr zetaS_target] at hi'
          obtain ⟨p, e, -⟩ := hi'; exact Sum.inl_ne_inr e
        · rw [attachChart_old_ne _ _ _ _ hy, mem_image_chartInl (𝒟.target y)] at hi'
          obtain ⟨q, e, h1⟩ := hi'
          cases Sum.inl_injective e
          exact SmallDiskStructure.marked_not_mem y i h1

end Disks

end GWMemoir.General
