import SFT.Filler.GluedOperator
import SFT.EllipsoidOrbits

/-!
# A chart near a broken curve and the filled Cauchy–Riemann operator in the same coordinates

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20, Definition 3.19, Section 3.8; *Lectures on Polyfolds and Symplectic Field
Theory* (arXiv 1808.07147), §11.4, §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.4 and 3.1.6.

Let `P = ([γ], T, k)` be a periodic orbit in `Q`, `c = (U, Φ)` an `OrbitChart` near `γ(S¹)`, `Φ ∘ γ` injective, and `Y` the M-polyfold of maps into
`ℝ × ℝⁿ` near the broken orbit `([Φ ∘ γ], T, k)`.  A smooth point `(0, u₀)` of `Y`, `u₀ = q_{p₀} + h₀`, is fixed, and all coordinates are centred there:
`x = ((r, p), k) ∈ (ℝ × ℝ⁴) ⊕ H^{3,δ}(D, ℝ × ℝⁿ)` are the coordinates of `⊕̄(r, q_{p₀ + p} + h₀ + k)` (`glueO`).

* `RetractData.conj`: the data of a chart in other coordinates.
* `exists_sheet_of`: a sheet of the coordinates of `Z_D` at given parameters; `exists_smooth_param`: smooth points of `Z_D` have smooth parameters.
* **`exists_centredChart`**: the inverse of `glueO` is a chart of `Y` near `(0, u₀)`, with the image `{x ∈ dom | π_{(r, p)}(h₀ + k) = h₀ + k}`.
* **`exists_orbitFilledChart`**: in this chart `crSec` is the Cauchy–Riemann operator of the curves, it has the filled version `SpliceFiller.fill`, and the
  zeros of the filled operator are the points of the image of the chart whose curves are solutions.
* `exists_cenZD_eq`: the points `(0, u₀)` of these theorems are all the smooth ones; **`exists_injective_orbitChart`**: such `(U, Φ)` and an extension of `J̃`
  exist near every periodic orbit.  The hypotheses hold for the orbits of an irrational ellipsoid (last example).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

/-! ## 1. Changes of coordinates -/

section Conj

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold Y} {E E' : ScBanach}

/-- **The data of a chart in other coordinates**: `τ : E' → E` is an sc-diffeomorphism with the inverse `σ`. -/
theorem RetractData.conj {C Ω : Set (E 0)} {R : E 0 → E 0} {π : E 0 → Y} {S : Set Y} {F : Y → E 0} (h : RetractData P C Ω R π S F)
    {C' : Set (E' 0)} (hC' : IsPartialQuadrant E' C') {τ : E' 0 → E 0} {σ : E 0 → E' 0} (hτ : IsScSmooth (E := E') (F := E) univ τ)
    (hσ : IsScSmooth (E := E) (F := E') univ σ) (h1 : ∀ x, σ (τ x) = x) (h2 : ∀ y, τ (σ y) = y) (hC : ∀ x, τ x ∈ C ↔ x ∈ C') :
    RetractData P C' (τ ⁻¹' Ω) (fun x => σ (R (τ x))) (fun x => π (τ x)) S (fun y => σ (F y)) := by
  have hτc : Continuous τ := continuousOn_univ.1 hτ.isSc1.isSc0.continuousOn_base
  have hΩ : IsOpen (τ ⁻¹' Ω) := h.isOpen.preimage hτc
  have hd := Orbit.isScDomain_of_isOpen hΩ
  have hu : ∀ G : ScBanach, IsScDomain G univ := fun G => Orbit.isScDomain_of_isOpen isOpen_univ
  have hne : (τ ⁻¹' Ω ∩ C').Nonempty := by
    obtain ⟨x, hx, hx'⟩ := h.nonempty
    exact ⟨σ x, by change τ (σ x) ∈ Ω; rw [h2]; exact hx, (hC _).1 (by rw [h2]; exact hx')⟩
  refine ⟨hC', hΩ, hne, ?_, fun x hx => ?_, fun x hx h3 => ?_, ?_, fun x hx h3 => ?_, ?_, fun y hy => ?_, fun x hx h3 h4 => ?_⟩
  · refine IsScSmooth.comp hd (hu E) hσ (IsScSmooth.comp hd (Orbit.isScDomain_of_isOpen h.isOpen) h.smooth_R
      (IsScSmooth.comp hd (hu E') hτ ((ScOperator.id _).isScSmooth hd) fun _ _ => mem_univ _) fun x hx => hx) fun _ _ => mem_univ _
  · exact (hC _).1 (by rw [h2]; exact h.R_mem _ ⟨hx.1, (hC x).2 hx.2⟩)
  · have h4 : R (τ x) ∈ Ω := by have := h3; change τ (σ (R (τ x))) ∈ Ω at this; rwa [h2] at this
    change σ (R (τ (σ (R (τ x))))) = σ (R (τ x))
    rw [h2, h.idem _ ⟨hx.1, (hC x).2 hx.2⟩ h4]
  · have h3 : ((relOpen_inter hC' hΩ).toMPolyfold hne).IsScSmoothMap ((relOpen_inter h.quadrant h.isOpen).toMPolyfold h.nonempty)
        fun x => ⟨τ x.1, x.2.1, (hC x.1).2 x.2.2⟩ := by
      refine (isScSmoothOn_relOpen_iff _ _).2 ?_
      exact IsScSmoothOn.comp (f := fun x : (τ ⁻¹' Ω ∩ C' : Set (E' 0)) => (x : E' 0)) (g := τ) (isScSmoothOn_sc isOpen_univ hτ)
        (isScSmoothMap_val (relOpen_inter hC' hΩ) hne) (mapsTo_univ _ _)
    exact IsScSmoothOn.comp (f := fun x : (τ ⁻¹' Ω ∩ C' : Set (E' 0)) => (⟨τ x.1, x.2.1, (hC x.1).2 x.2.2⟩ : (Ω ∩ C : Set (E 0))))
      (g := fun x : (Ω ∩ C : Set (E 0)) => π x) h.smooth_π h3 (mapsTo_univ _ _)
  · have h4 : R (τ x) ∈ Ω := by have := h3; change τ (σ (R (τ x))) ∈ Ω at this; rwa [h2] at this
    change π (τ (σ (R (τ x)))) = π (τ x)
    rw [h2, h.π_R _ ⟨hx.1, (hC x).2 hx.2⟩ h4]
  · exact IsScSmoothOn.comp (isScSmoothOn_sc isOpen_univ hσ) h.smooth_F (mapsTo_univ _ _)
  · obtain ⟨h3, h4, h5⟩ := h.F_mem y hy
    refine ⟨⟨by change τ (σ (F y)) ∈ Ω; rw [h2]; exact h3.1, (hC _).1 (by rw [h2]; exact h3.2)⟩, ?_, ?_⟩
    · rw [h2, h4]
    · rw [h2, h5]
  · have h5 : R (τ x) = τ x := by rw [← h2 (R (τ x))]; exact congrArg τ h3
    change σ (F (π (τ x))) = x
    rw [h.F_π _ ⟨hx.1, (hC x).2 hx.2⟩ h5 h4, h1]

/-- An sc-operator plus a smooth vector is sc-smooth. -/
lemma isScSmooth_op_add {X Z : ScBanach} (T : ScOperator X Z) {a : Z 0} (ha : ∀ m, a ∈ range (Z.toBase m)) :
    IsScSmooth (E := X) (F := Z) univ fun x => a + T 0 x :=
  (isScSmooth_constant (Orbit.isScDomain_of_isOpen isOpen_univ) ha).add (Orbit.isScDomain_of_isOpen isOpen_univ)
    (T.isScSmooth (Orbit.isScDomain_of_isOpen isOpen_univ))

lemma range_prod {X Z : ScBanach} {a : X 0} {b : Z 0} (ha : ∀ m, a ∈ range (X.toBase m)) (hb : ∀ m, b ∈ range (Z.toBase m)) (m : ℕ) :
    ((a, b) : (X.prod Z) 0) ∈ range ((X.prod Z).toBase m) := by
  obtain ⟨a', rfl⟩ := ha m
  obtain ⟨b', rfl⟩ := hb m
  exact ⟨(a', b'), ScBanach.prod_toBase _ _ _ _⟩

lemma range_neg {X : ScBanach} {a : X 0} (ha : ∀ m, a ∈ range (X.toBase m)) (m : ℕ) : -a ∈ range (X.toBase m) := by
  obtain ⟨a', rfl⟩ := ha m
  exact ⟨-a', map_neg _ _⟩

lemma range_op {X Z : ScBanach} (T : ScOperator X Z) {a : X 0} (ha : ∀ m, a ∈ range (X.toBase m)) (m : ℕ) : T 0 a ∈ range (Z.toBase m) := by
  obtain ⟨a', rfl⟩ := ha m
  exact ⟨T m a', T.toBase_comm m a'⟩

lemma range_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (a : W) (m : ℕ) :
    (a : (ScBanach.const W) 0) ∈ range ((ScBanach.const W).toBase m) := ⟨a, by rw [ScBanach.const_toBase]⟩

end Conj

/-! ## 2. Sheets at given parameters -/

section Sheet

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)

/-- **There is a sheet of the coordinates of `Z_D` at every `(p₀, h₀)`.** -/
theorem exists_sheet_of (v₀ : (zdSc o) 0) : ∃ Θ W κ, v₀ ∈ Θ ∧ Sheet D hγ₀ Θ W κ := by
  set x₀ := Classical.arbitrary D.X.Dec with hx₀
  set y₀ := Classical.arbitrary D.Y.Dec with hy₀
  obtain ⟨Θ, W, κ, hu, hS⟩ := exists_sheet (D := D) hγ₀ (zdLift hγ₀ x₀ y₀ v₀)
  obtain ⟨p, w⟩ := v₀
  obtain ⟨⟨p', w'⟩, hκ⟩ : ∃ v', κ (zdLift hγ₀ x₀ y₀ (p, w)) = v' := ⟨_, rfl⟩
  obtain ⟨m1, m2⟩ := hS.mem _ hu
  rw [hκ] at m1 m2
  obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := (zdLift_eq_iff hγ₀ x₀ x₀ y₀ y₀ p p' w w').1 m2
  simp only [vsub_self, neg_zero, smul_zero, add_zero, sub_zero] at e3 e4 e5
  have e6 : w' = w := e5.trans (rotSc_zero_apply _)
  -- the translation by `q = p' - p`, which has integral entries
  have key : ∀ v : (zdSc o) 0, zdLift (D := D) hγ₀ x₀ y₀ (((p' - p, 0) : (zdSc o) 0) + v) = zdLift hγ₀ x₀ y₀ v := by
    rintro ⟨q, u⟩
    refine (zdLift_eq_iff hγ₀ x₀ x₀ y₀ y₀ q (p' - p + q) u (0 + u)).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · change p'.1 - p.1 + q.1 = q.1; rw [e1]; ring
    · change p'.2.1 - p.2.1 + q.2.1 = q.2.1; rw [e2]; ring
    · change ((p'.2.2.1 - p.2.2.1 + q.2.2.1 : ℝ) : S1) = _
      rw [AddCircle.coe_add, AddCircle.coe_sub, e3]; simp
    · change ((p'.2.2.2 - p.2.2.2 + q.2.2.2 : ℝ) : S1) = _
      rw [AddCircle.coe_add, AddCircle.coe_sub, e4]; simp
    · simp only [vsub_self, neg_zero, zero_add]; exact (rotSc_zero_apply _).symm
  set a : (zdSc o) 0 := (p' - p, 0) with ha
  have hsm : ∀ m, -a ∈ range ((zdSc o).toBase m) := range_neg (range_prod (range_const _) fun m => ⟨0, map_zero _⟩)
  refine ⟨(fun v => a + v) ⁻¹' Θ, W, fun u => -a + κ u, ?_, hS.isOpen.preimage (continuous_const.add continuous_id), ?_, fun u hu' => ⟨?_, ?_⟩,
    fun v hv => ⟨?_, ?_⟩⟩
  · change ((p' - p + p, 0 + w) : (zdSc o) 0) ∈ Θ
    rw [sub_add_cancel, zero_add, ← e6]; exact m1
  · exact IsScSmoothOn.comp (g := fun v => -a + v) (isScSmoothOn_sc isOpen_univ (isScSmooth_op_add (ScOperator.id _) hsm)) hS.smooth (mapsTo_univ _ _)
  · change a + (-a + κ u) ∈ Θ
    rw [add_neg_cancel_left]; exact (hS.mem u hu').1
  · refine (key _).symm.trans ?_
    rw [add_neg_cancel_left]; exact (hS.mem u hu').2
  · have h1 := (hS.inv _ hv).1
    have h2 := key v
    exact h2 ▸ h1
  · have h1 := (hS.inv _ hv).2
    have h2 := key v
    refine (congrArg (fun u => -a + κ u) h2.symm).trans ?_
    exact (congrArg (fun u => -a + u) h1).trans (neg_add_cancel_left a v)

/-- **Every smooth point of `Z_D` has smooth parameters** `(p₀, h₀)`. -/
theorem exists_smooth_param (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {u₀ : ZD D o} (hu : u₀ ∈ (zdPolyfold D o).smoothSet) :
    ∃ (p₀ : Par4) (h₀ : (WeightedOrbit.sc o) 0), (∀ m, h₀ ∈ range ((WeightedOrbit.sc o).toBase m)) ∧ zdLift hγ₀ x₀ y₀ (p₀, h₀) = u₀ := by
  obtain ⟨W, κ, hW, hκ, hl⟩ := exists_zdLift_section (o := o) hγ₀ x₀ y₀ u₀
  refine ⟨(κ u₀).1, (κ u₀).2, fun m => ?_, hl _ hW⟩
  have h1 := hκ.mapsTo_levelSet m ⟨hW, mem_iInter.1 hu m⟩
  obtain ⟨z, h2⟩ : κ u₀ ∈ range ((zdSc o).toBase m) := ((scPolyfold (zdSc o)).mem_levelSet_iff (isChart_scChart _) (mem_univ _)).1 h1
  refine ⟨z.2, ?_⟩
  rw [ScBanach.prod_toBase] at h2
  exact congrArg Prod.snd h2

/-- **`exists_linChart` at given parameters** `v₀ = (p₀, h₀)`: the chart maps `(0, u₀)`, `u₀ = q_{p₀} + h₀`, to `((0, p₀), h₀)`. -/
theorem exists_linChart_of {β : ℝ → ℝ} (hβ : IsCutoff β) (v₀ : (zdSc o) 0) : ∃ (B : PhaseNorm (orbitLoop hγ₀)) (hk : (o.k : ℤ) ≠ 0)
    (Ω : Set ((coreSc N o.δ o.δ_pos.le o.δ_mono) 0)) (R : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0)
    (S : Set (YD D o hβ)) (F : YD D o hβ → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0)
    (_ : RetractData (yPolyfold D o hβ) (posC o) Ω R (glueC D hγ₀ hβ) S F),
    YD.node hβ (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) v₀) ∈ S ∧
      F (YD.node hβ (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) v₀)) = (((0 : ℝ), v₀.1), v₀.2) ∧
      (∀ x ∈ Ω, (x.1 : ℝ × Par4).1 < 1 ∧ (x.1 : ℝ × Par4) ∈ corePar o.T) ∧ ∀ x ∈ Ω ∩ posC o, R x = x ↔ projO hγ₀ hβ B hk x.1 x.2 = x.2 := by
  obtain ⟨hk, A, B, ε, -, hε⟩ := nonempty_linData hγ₀
  obtain ⟨Θ, W, κ, hv, hS⟩ := exists_sheet_of (D := D) hγ₀ v₀
  obtain ⟨hu, hκ⟩ := hS.inv _ hv
  obtain ⟨h1, hne⟩ := node_mem_chartS hγ₀ hβ A B hk hε hS hu
  refine ⟨B, hk, _, _, _, _, retractData hγ₀ hβ A B hk hε hS hne, h1, ?_, fun x hx => ⟨hx.2.1, hx.1.1⟩,
    fun x hx => linMap_eq_self_iff hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := x) hx.2 hx.1.1⟩
  set u₀ : ZD D o := zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) v₀
  have e1 : linK hγ₀ hβ A B hk (YD.node hβ u₀) = (⟨0, le_rfl, one_pos⟩, u₀) := by
    have e : (corK hβ hγ₀ A (YD.node hβ u₀)).1 = ⟨0, le_rfl, one_pos⟩ := congrArg Prod.fst (corK_node hβ hγ₀ A u₀)
    refine Prod.ext e ?_
    change linZD hγ₀ hβ B hk (corK hβ hγ₀ A (YD.node hβ u₀)).1 (corK hβ hγ₀ A (YD.node hβ u₀)).2 = u₀
    rw [corK_node]; exact linZD_zero hγ₀ hβ B hk hε u₀
  rw [chartF, e1]
  exact congrArg (fun v : (zdSc o) 0 => (((0 : ℝ), v.1), v.2)) hκ

end Sheet

/-! ## 3. The centred chart -/

section Centred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' : ℕ}
  {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}
  (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) (D : DiskPair) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (p₀ : Par4) (h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0)

variable (P) in
/-- The point `u₀ = q_{p₀} + h₀` of `Z_D`. -/
def cenZD : ZD D (orbitRN P c hi h0 hmono) :=
  zdLift (hatLoop_mem (P := P) c hi h0 hmono) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p₀, swapSc n δ h0.le hmono 0 h₀)

variable (P) in
/-- **The gluing map in the coordinates centred at `(0, u₀)`**: `((r, p), k) ↦ ⊕̄(r, q_{p₀ + p} + h₀ + k)`. -/
def glueO (x : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0) : YD D (orbitRN P c hi h0 hmono) hβ :=
  glueC D (hatLoop_mem (P := P) c hi h0 hmono) hβ (cenPar p₀ x.1, swapSc n δ h0.le hmono 0 (h₀ + x.2))

variable (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m))

omit hβ in
/-- **Every smooth point of `Z_D` is one of the `u₀ = q_{p₀} + h₀`**, `h₀` smooth. -/
theorem exists_cenZD_eq {u₀ : ZD D (orbitRN P c hi h0 hmono)} (hu : u₀ ∈ (zdPolyfold D (orbitRN P c hi h0 hmono)).smoothSet) :
    ∃ (p₀ : Par4) (h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0), (∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m)) ∧
      cenZD P c hi h0 hmono D p₀ h₀ = u₀ := by
  obtain ⟨p₀, h₁, h1, h2⟩ := exists_smooth_param (hatLoop_mem (P := P) c hi h0 hmono) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) hu
  exact ⟨p₀, unswapSc n δ h0.le hmono 0 h₁, range_op (unswapSc n δ h0.le hmono) h1, h2⟩

include hh in
/-- **The chart centred at `(0, u₀)`.**  Let `h₀` be smooth and `u₀ = q_{p₀} + h₀`.  There are data of a chart `h.chart` of `Y` near `(0, u₀)`, with the inverse
`glueO`, which maps `(0, u₀)` to `0`, and an open set `V ∋ (0, h₀)`, `V ⊆ {r < 1}`, such that the image of the chart consists of the `((r, p), k)` with `r ≥ 0`,
`(r, p) ∈ D`, `((r, p), h₀ + k) ∈ V` and `π_{(r, p)}(h₀ + k) = h₀ + k`; `π` is the projection of the data `OrbitChart.neck`.  The domain of the chart can be
chosen in any given neighbourhood `𝒲` of `(0, u₀)`. -/
theorem exists_centredChart {𝒲 : Set (YD D (orbitRN P c hi h0 hmono) hβ)} (h𝒲 : IsOpen 𝒲) (hn𝒲 : YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) ∈ 𝒲) :
    ∃ (Ω : Set (((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0))
    (R : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 →
      ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
    (S : Set (YD D (orbitRN P c hi h0 hmono) hβ))
    (F : YD D (orbitRN P c hi h0 hmono) hβ → ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
    (h : RetractData (yPolyfold D (orbitRN P c hi h0 hmono) hβ) ({v : ℝ × Par4 | 0 ≤ v.1} ×ˢ univ) Ω R (glueO P c hi h0 hmono D hβ p₀ h₀) S F)
    (V : Set ((ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0)),
    S ⊆ 𝒲 ∧ IsOpen V ∧ ((0 : ℝ × Par4), h₀) ∈ V ∧ (∀ x ∈ V, x.1.1 < 1) ∧ YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) ∈ S ∧
      F (YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀)) = 0 ∧
      ∀ x, x ∈ h.chart.model.O ↔ (0 ≤ x.1.1 ∧ x.1 ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∧ (x.1, h₀ + x.2) ∈ V) ∧
        (c.neck γ.2 hA (k_ne_zero P) P.T p₀).projOp (ℓ := 3) (by norm_num) δ h0.le hmono hβ x.1 0 (h₀ + x.2) = h₀ + x.2 := by
  obtain ⟨B, hk, Ω, R, S, F, hd, hnode, hF, hΩ, hfix⟩ := exists_linChart_of (D := D) (hatLoop_mem (P := P) c hi h0 hmono) hβ
    ((p₀, swapSc n δ h0.le hmono 0 h₀) : (zdSc (orbitRN P c hi h0 hmono)) 0)
  -- the change of coordinates
  let X := (ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))
  let Z := (ScBanach.const (ℝ × Par4)).prod (orbitSc n δ h0.le hmono)
  let a : Z 0 := (((0 : ℝ), p₀), swapSc n δ h0.le hmono 0 h₀)
  let b : X 0 := (((0 : ℝ), p₀), h₀)
  let τ : X 0 → Z 0 := fun x => a + prodOp (ScOperator.id _) (swapSc n δ h0.le hmono) 0 x
  let σ : Z 0 → X 0 := fun z => -b + prodOp (ScOperator.id _) (unswapSc n δ h0.le hmono) 0 z
  have hτ : IsScSmooth (E := X) (F := Z) univ τ := isScSmooth_op_add _ (range_prod (range_const _) (range_op _ hh))
  have hσ : IsScSmooth (E := Z) (F := X) univ σ := isScSmooth_op_add _ (range_neg (range_prod (range_const _) hh))
  have h1 : ∀ x, σ (τ x) = x := fun x => neg_add_cancel_left b x
  have h2 : ∀ z, τ (σ z) = z := fun z => add_neg_cancel_left a z
  have hτe : ∀ x : X 0, τ x = (cenPar p₀ x.1, swapSc n δ h0.le hmono 0 (h₀ + x.2)) := fun x =>
    Prod.ext (Prod.ext (zero_add _) rfl) (map_add _ _ _).symm
  have hτ0 : σ a = 0 := by
    have e : τ 0 = a := by change a + prodOp _ _ 0 0 = a; rw [map_zero, add_zero]
    rw [← e]; exact h1 0
  have hC : ∀ x, τ x ∈ posC (orbitRN P c hi h0 hmono) ↔ x ∈ ({v : ℝ × Par4 | 0 ≤ v.1} ×ˢ univ : Set (X 0)) := fun x => by
    rw [hτe]; exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  have hc := hd.conj ((isPartialQuadrant_nonneg (W := Par4)).prod_univ (pairSc 3 δ h0.le hmono (Option (Fin n)))) hτ hσ h1 h2 hC
  have hg : (fun x => glueC D (hatLoop_mem (P := P) c hi h0 hmono) hβ (τ x)) = glueO P c hi h0 hmono D hβ p₀ h₀ := funext fun x => congrArg _ (hτe x)
  rw [hg] at hc
  replace hc := hc.restrict h𝒲
  replace hnode := (show _ ∈ S ∩ 𝒲 from ⟨hnode, hn𝒲⟩)
  have hF1 := (congrArg σ hF).trans hτ0
  have hm0 := hc.F_mem _ hnode
  rw [hF1] at hm0
  have hΩ' : ∀ x ∈ τ ⁻¹' Ω, x.1.1 < 1 ∧ x.1 ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D := fun x hx => by
    have e := hΩ _ hx
    rw [hτe] at e
    exact e
  have hfix' : ∀ x ∈ τ ⁻¹' Ω, 0 ≤ x.1.1 → (σ (R (τ x)) = x ↔
      (c.neck γ.2 hA (k_ne_zero P) P.T p₀).projOp (ℓ := 3) (by norm_num) δ h0.le hmono hβ x.1 0 (h₀ + x.2) = h₀ + x.2) := fun x hx hr => by
    have g3 := hfix (τ x) ⟨hx, (hC x).2 ⟨hr, mem_univ _⟩⟩
    have g4 : σ (R (τ x)) = x ↔ R (τ x) = τ x := ⟨fun h => by rw [← h2 (R (τ x)), h], fun h => by rw [h, h1]⟩
    refine g4.trans (g3.trans ?_)
    rw [hτe]
    have g5 := linProj_eq_neck c hi h0 hmono hβ B hA hk p₀ (hΩ' x hx).2 hr (swapSc n δ h0.le hmono 0 (h₀ + x.2))
    exact (Eq.congr_left g5).trans ⟨fun h => congrArg (unswapSc n δ h0.le hmono 0) h, fun h => congrArg (swapSc n δ h0.le hmono 0) h⟩
  clear_value τ σ
  obtain ⟨U, hU, eU⟩ := continuousOn_iff'.1 hc.continuousOn_π _ hc.smooth_F.isOpen
  have hcs : Continuous fun y : (ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0 => ((y.1, y.2 - h₀) : X 0) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hxV : ∀ x : X 0, ((x.1, h₀ + x.2 - h₀) : X 0) = x := fun x => Prod.ext rfl (add_sub_cancel_left _ _)
  refine ⟨_, _, _, _, hc, _, inter_subset_right, (hU.inter hc.isOpen).preimage hcs, ?_, fun x hx => (hΩ' _ hx.2).1, hnode, hF1, fun x => ?_⟩
  · have e := (Set.ext_iff.1 eU 0).1 ⟨by change glueO P c hi h0 hmono D hβ p₀ h₀ 0 ∈ S ∩ 𝒲; rw [hm0.2.2]; exact hnode, hm0.1⟩
    have e2 : (((0 : ℝ × Par4), h₀ - h₀) : X 0) = 0 := Prod.ext rfl (sub_self _)
    have e3 : (((0 : ℝ × Par4), h₀ - h₀) : X 0) ∈ U ∩ τ ⁻¹' Ω := by rw [e2]; exact ⟨e.1, hm0.1.1⟩
    exact e3
  · have e5 := Set.ext_iff.1 eU x
    constructor
    · rintro ⟨g1, g2, g3⟩
      refine ⟨⟨g1.2.1, (hΩ' x g1.1).2, ?_⟩, (hfix' x g1.1 g1.2.1).1 g3⟩
      have g4 : ((x.1, h₀ + x.2 - h₀) : X 0) ∈ U ∩ τ ⁻¹' Ω := (hxV x).symm ▸ ⟨(e5.1 ⟨g2, g1⟩).1, g1.1⟩
      exact g4
    · rintro ⟨⟨g1, g2, g3⟩, g4⟩
      have g5 : ((x.1, h₀ + x.2 - h₀) : X 0) ∈ U ∩ τ ⁻¹' Ω := g3
      replace g5 : x ∈ U ∩ τ ⁻¹' Ω := hxV x ▸ g5
      have g6 : x ∈ τ ⁻¹' Ω ∩ ({v : ℝ × Par4 | 0 ≤ v.1} ×ˢ univ : Set (X 0)) := ⟨g5.2, g1, mem_univ _⟩
      exact ⟨g6, (e5.2 ⟨g5.1, g6⟩).1, (hfix' x g5.2 g1).2 g4⟩

end Centred

/-! ## 4. The filled operator in the chart -/

section Filled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' : ℕ}
  {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **The chart at a broken curve and the filled Cauchy–Riemann operator in the same coordinates.**  Let `P = ([γ], T, k)` be a periodic orbit, `(U, Φ)` an
`OrbitChart` with `Φ ∘ γ` injective, `dim Q = n`, `𝐉 = A` an extension of `J̃` to `ℝ × ℝⁿ`, `δ` the weights of a weight sequence, `h₀` smooth, `u₀ = q_{p₀} + h₀`.  There are
data of a chart `h.chart` of the M-polyfold `Y`, with the inverse `glueO : ((r, p), k) ↦ ⊕̄(r, q_{p₀ + p} + h₀ + k)`, which maps `(0, u₀)` to `0`, and an open
`V ∋ (0, h₀)`, such that

* the image of the chart is the retract `{x ∈ dom | r(x) = x}` of the base retraction `r((r, p), k) = ((r, p), π_{(r, p)}(h₀ + k) - h₀)` of the splicing;
* `crSec(x)` represents the Cauchy–Riemann operator of the curve `glueO x` (`IsCR`): `⊕̂_a(crSec(x)) = ½(∂_s w + 𝐉(w̄) ∂_t w)` for `r > 0`, and the pair of these
  expressions for the two maps for `r = 0`;
* the filled operator `fill` is a filled version of `crSec` at `0`, for the strong bundle retraction over `r`;
* the zeros of the filled operator are the points of the image of the chart whose curves are solutions almost everywhere.

The domain `W` of the chart lies in a given neighbourhood `𝒲` of `(0, u₀)`.  The curves have values in `ℝ × ℝⁿ`; where they lie in `ℝ × Φ(U)`, `½(∂_s w + 𝐉(w̄) ∂_t w)` is the operator for `J̃` (`dbarAt_comp`). -/
theorem exists_orbitFilledChart (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n))
    (hi : Injective (c.Φ ∘ γ.1)) (hn : n = finrank ℝ E) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A)
    (hE : c.Extends J A) (w : WeightSequence J) (D : DiskPair) {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4) :
    let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
    let h0 : 0 < δ 0 := (w.δ 0).pos _
    let hmono : StrictMono δ := w.strictMono _
    let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
    ∃ hF : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → N.IsoAt le_rfl δ h0.le hmono hβ v,
      let S := N.spliceFiller le_rfl δ h0 hmono hβ hF
      ∀ {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m))
        {𝒲 : Set (YD D (orbitRN P c hi h0 hmono) hβ)} (_ : IsOpen 𝒲) (_ : YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) ∈ 𝒲),
        ∃ (Ω : Set (((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0))
          (R : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 →
            ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
          (W : Set (YD D (orbitRN P c hi h0 hmono) hβ))
          (F : YD D (orbitRN P c hi h0 hmono) hβ → ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
          (h : RetractData (yPolyfold D (orbitRN P c hi h0 hmono) hβ) ({v : ℝ × Par4 | 0 ≤ v.1} ×ˢ univ) Ω R (glueO P c hi h0 hmono D hβ p₀ h₀) W F)
          (V : Set ((ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0)) (hV : IsOpen V) (hm : ((0 : ℝ × Par4), h₀) ∈ V),
          W ⊆ 𝒲 ∧ (∀ x ∈ V, x.1.1 < 1) ∧
          (yPolyfold D (orbitRN P c hi h0 hmono) hβ).IsChart h.chart ∧
          YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) ∈ W ∧ F (YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀)) = 0 ∧
          (∀ x, x ∈ h.chart.model.O ↔ x ∈ S.cdom V h₀ ∧ StrongRetr.r (S.retr h₀) x = x) ∧
          (∀ x ∈ S.cdom V h₀, IsCR hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) A (glueO P c hi h0 hmono D hβ p₀ h₀ x)
            (orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x))) ∧
          IsFilledVersion (SpliceFiller.relOpen (S := S) h₀ isPartialQuadrant_nonneg hV) (S.isStrongBundleRetraction isPartialQuadrant_nonneg hV hh)
            (SpliceFiller.zero_mem (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).2 (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 hm
              (projOp_neck_zero hβ c γ.2 hA (k_ne_zero P) P.T p₀ h0.le hmono (by omega) h₀))
            (fun x => orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x)) (S.fill (orbCR P c h0 hmono hA p₀ hβ) h₀) ∧
          ∀ x ∈ S.cdom V h₀, S.fill (orbCR P c h0 hmono hA p₀ hβ) h₀ x = 0 ↔ x ∈ h.chart.model.O ∧
            IsCR hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) A (glueO P c hi h0 hmono D hβ p₀ h₀ x) 0 := by
  intro δ h0 hmono N
  obtain ⟨hF, hfill⟩ := isFilledVersion_orbit (ℓ := 2) le_rfl hβ hP hγ c ((Fintype.card_fin n).trans hn) hA hE w p₀
  refine ⟨hF, ?_⟩
  intro S h₀ hh 𝒲 h𝒲 hn𝒲
  obtain ⟨Ω, R, W, F, h, V, hW, hV, hm, hV1, hnode, hF0, hO⟩ := exists_centredChart (P := P) c hi h0 hmono hA D hβ p₀ h₀ hh h𝒲 hn𝒲
  have hO' : ∀ x, x ∈ h.chart.model.O ↔ x ∈ S.cdom V h₀ ∧ StrongRetr.r (S.retr h₀) x = x := fun x => by
    refine (hO x).trans ⟨fun ⟨⟨g1, g2, g3⟩, g4⟩ => ⟨⟨g1, g2, g3, ?_⟩, Prod.ext rfl ?_⟩, fun ⟨⟨g1, g2, g3, _⟩, g5⟩ => ⟨⟨g1, g2, g3⟩, ?_⟩⟩
    · have e : S.base (SpliceFiller.tr h₀ x) = SpliceFiller.tr h₀ x := Prod.ext rfl g4
      rw [e]; exact g3
    · change S.π x.1 0 (h₀ + x.2) - h₀ = x.2
      exact (congrArg (· - h₀) g4).trans (add_sub_cancel_left _ _)
    · have e : S.π x.1 0 (h₀ + x.2) - h₀ = x.2 := congrArg Prod.snd g5
      exact (sub_eq_iff_eq_add'.1 e)
  have hCR : ∀ x ∈ S.cdom V h₀, IsCR hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) A (glueO P c hi h0 hmono D hβ p₀ h₀ x)
      (orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x)) := fun x hx => by
    have hr : x.1.1 ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hV1 (SpliceFiller.tr h₀ x) hx.2.2.1⟩
    have h3 := isCR_crSec c hi h0 hmono hA p₀ hP hγ hE hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) ⟨x.1.1, hr⟩ x.1.2 hx.2.1
      (swapSc n δ h0.le hmono 0 (h₀ + x.2))
    have e : glueO P c hi h0 hmono D hβ p₀ h₀ x = orbPt P c hi h0 hmono p₀ hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
        ⟨x.1.1, hr⟩ x.1.2 (swapSc n δ h0.le hmono 0 (h₀ + x.2)) :=
      congrArg (glueBar hβ) (Prod.ext (Subtype.ext (toIco_coe hr)) rfl)
    rw [e]; exact h3
  refine ⟨Ω, R, W, F, h, V, hV, hm, hW, hV1, h.isChart, hnode, hF0, hO', hCR, hfill hV hh hm, fun x hx => ⟨fun h3 => ?_, fun ⟨h3, h4⟩ => ?_⟩⟩
  · have hxD : x.1 ∈ S.D ∩ S.C := ⟨hx.2.1, hx.1⟩
    have g1 : S.ρ x.1 0 (orbCR P c h0 hmono hA p₀ hβ (S.base (SpliceFiller.tr h₀ x))) = orbCR P c h0 hmono hA p₀ hβ (S.base (SpliceFiller.tr h₀ x)) :=
      rhoOp_idem hβ (N.lt_half hxD) 0 _
    have g2 : orbCR P c h0 hmono hA p₀ hβ (S.base (SpliceFiller.tr h₀ x)) = 0 := by
      have e := congrArg (S.ρ x.1 0) h3
      rw [SpliceFiller.fill, map_add, S.ρ_G _ hxD, add_zero, map_zero] at e
      exact g1.symm.trans e
    have g3 : S.G x.1 0 (h₀ + x.2) = 0 := by
      have e := h3
      rw [SpliceFiller.fill, g2, zero_add] at e
      exact e
    have g4 : S.base (SpliceFiller.tr h₀ x) = SpliceFiller.tr h₀ x := Prod.ext rfl (S.eq_of_G _ hxD _ g3)
    rw [g4] at g2
    refine ⟨(hO' x).2 ⟨hx, Prod.ext rfl ((congrArg (· - h₀) (S.eq_of_G _ hxD _ g3)).trans (add_sub_cancel_left _ _))⟩, ?_⟩
    have g5 := hCR x hx
    rwa [g2] at g5
  · have hxD : x.1 ∈ S.D ∩ S.C := ⟨hx.2.1, hx.1⟩
    have g1 : S.π x.1 0 (h₀ + x.2) = h₀ + x.2 := ((hO x).1 h3).2
    have g2 : S.base (SpliceFiller.tr h₀ x) = SpliceFiller.tr h₀ x := Prod.ext rfl g1
    have g3 : S.G x.1 0 (h₀ + x.2) = 0 := by rw [← g1]; exact S.G_π _ hxD _
    rw [SpliceFiller.fill, g2, g3, add_zero]
    exact (hCR x hx).unique hβ _ _ h4

/-- **The hypotheses on `(U, Φ)` and `𝐉` hold for a tube**: near every periodic orbit there are an `OrbitChart` which is a diffeomorphism from `U` onto an open
subset of `ℝⁿ`, so `Φ ∘ γ` is injective, and an extension of `J̃`. -/
theorem exists_injective_orbitChart (hn' : 2 ≤ n') (J : H.CompatibleJ) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (hn : n = finrank ℝ E) :
    ∃ (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (e : OpenPartialHomeomorph Q (Fin n → ℝ))
      (A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)), e.source = c.U ∧ ⇑e = c.Φ ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target ∧ Injective (c.Φ ∘ γ.1) ∧ ContDiff ℝ ∞ A ∧ c.Extends J A := by
  obtain ⟨c, e, A, h1, h2, h3, hA, hE⟩ := exists_orbitTube hn' J hP hγ ((Fintype.card_fin n).trans hn)
  refine ⟨c, e, A, h1, h2, h3, fun s t hst => γ.2.inj (e.injOn (h1 ▸ c.mem s) (h1 ▸ c.mem t) ?_), hA, hE⟩
  rw [h2]; exact hst

end Filled

open SFT.Ellipsoid in
/-- **The hypotheses of `exists_orbitFilledChart` hold at the orbits `z₂ = 0`, of every covering number, of an irrational ellipsoid.** -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ (b : ℝ) (hb : 1 ≤ b) (γ : EmbeddedLoop R3 S3)
    (c : OrbitChart R3 (γ.1 : S1 → S3) (Fin 3)) (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)),
    IsReebOrbit (ellSH hb) (circOrb hb k hk) ∧ γ ∈ (circOrb hb k hk).reps ∧ Injective (c.Φ ∘ γ.1) ∧ ContDiff ℝ ∞ A ∧
      c.Extends (ellCJ hb) A ∧ Nonempty (WeightSequence (ellCJ hb)) := by
  have hb : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hP := isReebOrbit_circle hb k hk
  have hγ : (⟨circ √2, isEmbeddedLoop_circ hb⟩ : EmbeddedLoop _ _) ∈ (circOrb hb k hk).reps := rfl
  obtain ⟨c, -, A, -, -, -, h1, h2, h3⟩ := exists_injective_orbitChart (n := 3) le_rfl (ellCJ hb) hP hγ (by simp)
  exact ⟨√2, hb, _, c, A, hP, hγ, h1, h2, h3, exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb irrational_sqrt_two)⟩

end SFT.Filler
