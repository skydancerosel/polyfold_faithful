import SFT.Building.TrivialCylinder
import SFT.Orbit.CircleDegree

/-!
# The orientation of the circle in a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1, the definition of a trivial cylinder. In `BuildingData.IsTrivialCyl` the
cylinder is given by a homeomorphism `g : (-1, 1) × S¹ → C ∖ {z, z'}`, without a condition on orientations. **No condition is needed**: as
`u(g(r, t))` is close to `γ(kt + θ)` near the ends and `k ≥ 1`, the asymptotics of `u` at the punctures determine the direction of the circles.

* `cylAng w = t` for `w = e^{-2π(s+it)}`.
* `NodedSurface.EndRep.tendsto_u_circle`: `u → γ(ε k t₀)` for `s → ∞` and `t → t₀`.
* **`NodedSurface.EndRep.hasDegree`**: circles near a puncture with sign `ε`, on which `u` is close to `γ(kt + θ)`, have degree `ε` in the
  positive polar coordinates.
* **`BuildingData.IsBuilding.hasDegree_trivialCyl`**: for a trivial cylinder the circles `t ↦ g(r, t)` have degree `1` around the positive
  puncture for `r` near `1`, and degree `-1` around the negative puncture for `r` near `-1`, as for `(s, t) ↦ e^{-2π(s+it)}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-- The angle `t` of `w = e^{-2π(s+it)}`. -/
def cylAng (w : ℂ) : S¹ := ((cyl w).2 : S¹)

theorem cylAng_eq {w : ℂ} (hw : w ≠ 0) : cylAng w = (cylHomeo.symm ⟨w, hw⟩).2 := by
  have h : cylHomeo ((cyl w).1, ((cyl w).2 : S¹)) = ⟨w, hw⟩ :=
    Subtype.ext ((cylMap_coe _ _).trans (expPolar_cyl hw))
  rw [← h, Homeomorph.symm_apply_apply]; rfl

theorem continuous_cylAng {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} (hf : Continuous f) (h0 : ∀ y, f y ≠ 0) :
    Continuous fun y => cylAng (f y) := by
  simp_rw [fun y => cylAng_eq (h0 y)]
  exact continuous_snd.comp (cylHomeo.symm.continuous.comp (hf.subtype_mk h0))

theorem cyl_fst {w : ℂ} (hw : w ≠ 0) : Real.exp (-2 * Real.pi * (cyl w).1) = ‖w‖ := by
  rw [← General.norm_expPolar', expPolar_cyl hw]

theorem HasDegree.zsmul {f : S¹ → S¹} {d : ℤ} (h : HasDegree f d) (m : ℤ) : HasDegree (fun t => m • f t) (m * d) := by
  obtain ⟨F, hF, h1, h2⟩ := h
  refine ⟨fun t => m * F t, by fun_prop, fun t => ?_, fun t => ?_⟩
  · beta_reduce; rw [← h1, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  · simp only [h2]; push_cast; ring

namespace NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {X : NodedSurface} {k : ℕ} {δ ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q}
  {φ : OpenPartialHomeomorph X.S ℂ} {c : ℝ} {γ : EmbeddedLoop E Q}

/-- **Convergence at the end, jointly in `(s, t)`.** -/
theorem EndRep.tendsto_u_circle (hk : 3 ≤ k) (h : X.EndRep k δ ε P a u φ c γ) {d : ℤ} (hd : (d : ℝ) = ε * P.k) (t₀ : S¹)
    {U : Set Q} (hU : U ∈ 𝓝 (γ.1 (d • t₀))) :
    ∃ s : ℝ, ∃ I ∈ 𝓝 t₀, ∀ p : ℝ × ℝ, s ≤ p.1 → (p.2 : S¹) ∈ I → u (X.polar φ p) ∈ U := by
  obtain ⟨V, hVU, hV, htV⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun t : S¹ => γ.1 (d • t) := γ.2.continuous.comp (continuous_zsmul d)
  obtain ⟨I, hI, hIV, hIc⟩ := exists_mem_nhds_isClosed_subset ((hV.preimage hc).mem_nhds htV)
  have h1 : IsOpen {z : ℝ × Q | z.2 ∈ V ∨ ((z.1 : ℝ) : S¹) ∉ I} :=
    (hV.preimage continuous_snd).union (hIV.isOpen_compl.preimage ((AddCircle.continuous_mk' 1).comp continuous_fst))
  have h2 : ∀ t : ℝ, ({q | q ∈ V ∨ ((t + 1 : ℝ) : S¹) ∉ I} : Set Q) = {q | q ∈ V ∨ (t : S¹) ∉ I} := fun t => by
    have : ((t + 1 : ℝ) : S¹) = t := by rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    simp only [this]
  have h3 : ∀ t : ℝ, γ.1 ((ε * P.k * t : ℝ) : S¹) ∈ {q | q ∈ V ∨ (t : S¹) ∉ I} := fun t => by
    by_cases ht : (t : S¹) ∈ I
    · refine Or.inl ?_
      have h1 : γ.1 (d • (t : S¹)) ∈ V := hIc ht
      rwa [← AddCircle.coe_zsmul, zsmul_eq_mul, hd] at h1
    · exact Or.inr ht
  obtain ⟨s, hs⟩ := h.eventually_mem hk h1 h2 h3
  exact ⟨s, I, hI, fun p hp hpI => hVU ((hs p hp).resolve_right fun h => h hpI)⟩

/-- **The degree of circles near a puncture.** Let `g : R × S¹ → S ∖ {z}` be a family of circles which converges to `z`, and let
`u(g(r, t))` converge to `γ(kt + θ)`, locally uniformly in `t`. Then the circles have degree `ε` around `z`. -/
theorem EndRep.hasDegree (hk : 3 ≤ k) (hε : IsEndSign ε) {z : X.S} (hφ : X.IsHolChart φ z) {θ θ' : S¹}
    (h : X.EndRep k δ ε P a u φ c (loopRot γ θ')) {R : Type*} [TopologicalSpace R] {l : Filter R} {g : R × S¹ → X.S}
    (hg : Continuous g) (hgz : Tendsto g (l ×ˢ ⊤) (𝓝 z)) (hne : ∀ p, g p ≠ z)
    (hu : ∀ t₀, Tendsto (fun p => u (g p)) (l ×ˢ 𝓝 t₀) (𝓝 (γ.1 (P.k • t₀ + θ)))) {e : ℤ} (he : (e : ℝ) = ε) :
    ∀ᶠ r in l, (∀ t, g (r, t) ∈ φ.source) ∧ HasDegree (fun t => cylAng (φ (g (r, t)))) e := by
  have hz : z ∈ φ.source := hφ.1
  have hz0 : φ z = 0 := hφ.2.1
  have hd : ((e * P.k : ℤ) : ℝ) = ε * P.k := by push_cast; rw [he]
  have h0 : ∀ y ∈ φ.source, y ≠ z → φ y ≠ 0 := fun y hy hyz h1 => hyz (φ.injOn hy hz (h1.trans hz0.symm))
  -- `s → ∞`
  have hφg : Tendsto (fun p => φ (g p)) (l ×ˢ ⊤) (𝓝 0) := by
    have := (φ.continuousAt hz).tendsto; rw [hz0] at this; exact this.comp hgz
  have hsrc : ∀ᶠ p in l ×ˢ (⊤ : Filter S¹), g p ∈ φ.source := hgz (φ.open_source.mem_nhds hz)
  have hs : ∀ s : ℝ, ∀ᶠ p in l ×ˢ (⊤ : Filter S¹), s ≤ (cyl (φ (g p))).1 := fun s => by
    have h1 : ∀ᶠ y in 𝓝 ‖(0 : ℂ)‖, y < Real.exp (-2 * Real.pi * s) := Iio_mem_nhds (by rw [norm_zero]; exact Real.exp_pos _)
    filter_upwards [hφg.norm.eventually h1, hsrc] with p hp hp'
    rw [← cyl_fst (h0 _ hp' (hne p)), Real.exp_lt_exp] at hp
    have := Real.pi_pos
    nlinarith
  -- the two parametrizations of the orbit are close
  let D : R × S¹ → S¹ := fun p => (e * P.k) • cylAng (φ (g p)) + θ' - ((P.k : ℤ) • p.2 + θ)
  have hD : ∀ t₀, {p | ‖D p‖ < 1 / 2} ∈ l ×ˢ 𝓝 t₀ := fun t₀ => by
    by_contra hcon
    have hN : (l ×ˢ 𝓝 t₀ ⊓ 𝓟 {p | ‖D p‖ < 1 / 2}ᶜ).NeBot := ⟨fun hb => hcon (mem_iff_inf_principal_compl.2 hb)⟩
    obtain ⟨F, hF, hFD⟩ : ∃ F : Ultrafilter (R × S¹), (F : Filter (R × S¹)) ≤ l ×ˢ 𝓝 t₀ ∧
        (F : Filter (R × S¹)) ≤ 𝓟 {p | ‖D p‖ < 1 / 2}ᶜ :=
      ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left, (Ultrafilter.of_le _).trans inf_le_right⟩
    have hFt : (F : Filter (R × S¹)) ≤ l ×ˢ ⊤ := hF.trans (prod_mono_right _ le_top)
    obtain ⟨t₁, ht₁⟩ : ∃ t₁, Tendsto (fun p => cylAng (φ (g p))) F (𝓝 t₁) := by
      obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.ultrafilter_le_nhds (F.map fun p => cylAng (φ (g p))) (by simp)
      exact ⟨t₁, ht₁⟩
    have h1 : Tendsto (fun p => u (g p)) F (𝓝 ((loopRot γ θ').1 ((e * P.k) • t₁))) := by
      intro U hU
      obtain ⟨s, I, hI, hsI⟩ := h.tendsto_u_circle hk hd t₁ hU
      refine mem_map.2 ?_
      filter_upwards [hFt (hs s), hFt hsrc, ht₁ hI] with p hp hp' hpI
      have h2 := hsI (cyl (φ (g p))) hp hpI
      rwa [polar, expPolar_cyl (h0 _ hp' (hne p)), φ.left_inv hp'] at h2
    have h2 : (e * P.k) • t₁ + θ' = P.k • t₀ + θ := γ.2.inj (tendsto_nhds_unique h1 ((hu t₀).mono_left hF))
    have h3 : Tendsto D F (𝓝 0) := by
      have h4 : Tendsto (fun p : R × S¹ => p.2) F (𝓝 t₀) := tendsto_snd.mono_left hF
      have h5 := ((ht₁.const_smul (e * P.k)).add_const θ').sub ((h4.const_smul (P.k : ℤ)).add_const θ)
      rwa [h2, natCast_zsmul, sub_self] at h5
    have h6 : ∀ᶠ p in (F : Filter (R × S¹)), ‖D p‖ < 1 / 2 := by
      have h7 : ∀ᶠ y in 𝓝 ‖(0 : S¹)‖, y < (1 : ℝ) / 2 := Iio_mem_nhds (by rw [norm_zero]; norm_num)
      exact h3.norm.eventually h7
    obtain ⟨p, hp, hp'⟩ := (h6.and (le_principal_iff.1 hFD)).exists
    exact hp' hp
  have hD' : {p | ‖D p‖ < 1 / 2} ∈ l ×ˢ (⊤ : Filter S¹) := by
    rw [← nhdsSet_univ]; exact isCompact_univ.mem_prod_nhdsSet_of_forall fun t _ => hD t
  filter_upwards [mem_prod_top.1 hD', mem_prod_top.1 hsrc] with r hr hr'
  refine ⟨hr', ?_⟩
  have hcont : Continuous fun t : S¹ => cylAng (φ (g (r, t))) := by
    refine continuous_cylAng (φ.continuousOn.comp_continuous (hg.comp (Continuous.prodMk_right r)) hr') fun t => ?_
    exact h0 _ (hr' t) (hne _)
  obtain ⟨m, hm⟩ := exists_hasDegree hcont
  have h7 : HasDegree (fun t => (e * P.k) • cylAng (φ (g (r, t))) + θ') (P.k : ℤ) :=
    (hasDegree_zsmul_add (P.k : ℤ) θ).of_norm_sub_lt (((continuous_zsmul _).comp hcont).add continuous_const) hr
  have h8 : HasDegree (fun t => (e * P.k) • cylAng (φ (g (r, t))) + θ') (e * P.k * m + 0) :=
    (hm.zsmul _).add (by simpa using hasDegree_zsmul_add 0 θ')
  have h9 := h7.unique h8
  have hk0 : (P.k : ℤ) ≠ 0 := by have := P.one_le; omega
  have h10 : e * m = 1 := by
    have : (P.k : ℤ) * (e * m) = P.k * 1 := by linarith
    exact mul_left_cancel₀ hk0 this
  have h11 : m = e := by
    have h12 : e = 1 ∨ e = -1 := by
      rcases hε with h | h <;> rw [h] at he
      · exact Or.inl (by exact_mod_cast he)
      · exact Or.inr (by exact_mod_cast he)
    rcases h12 with rfl | rfl <;> omega
  exact h11 ▸ hm

end NodedSurface

namespace BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The homeomorphism `g` of a trivial cylinder has the orientation of `(s, t) ↦ e^{-2π(s+it)}`** on the circles near both ends, in all
holomorphic coordinates: this is a consequence of the other conditions. -/
theorem IsBuilding.hasDegree_trivialCyl (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)
    {z z' : X.S} (hz : z ∈ B.posAll) (hz' : z' ∈ B.negAll) (ho : B.orbit z = B.orbit z') {P : orbits H} (hP : B.orbit z = some P)
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {C : Set X.S}
    (g : (Ioo (-1 : ℝ) 1 × S¹) ≃ₜ ↥(C \ {z, z'})) {h : ℝ × ℝ × S¹ → Q} {θ θ' : ℝ → S¹}
    (hg : Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[<] 1)) (𝓝 z))
    (hg' : Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[>] (-1))) (𝓝 z'))
    (hh : ContinuousOn h (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ univ)) (hu : ∀ p, h (0, p.1, p.2) = B.u (g p))
    (hθ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, h (τ, 1, t) = γ.1 (P.1.k • t + θ τ) ∧ h (τ, -1, t) = γ.1 (P.1.k • t + θ' τ))
    {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) (hφ' : X.IsHolChart φ' z') :
    (∀ᶠ r in comap ((↑) : Ioo (-1 : ℝ) 1 → ℝ) (𝓝[<] 1), (∀ t, (g (r, t) : X.S) ∈ φ.source) ∧
      HasDegree (fun t => cylAng (φ (g (r, t)))) 1) ∧
    ∀ᶠ r in comap ((↑) : Ioo (-1 : ℝ) 1 → ℝ) (𝓝[>] (-1)), (∀ t, (g (r, t) : X.S) ∈ φ'.source) ∧
      HasDegree (fun t => cylAng (φ' (g (r, t)))) (-1) := by
  have hgc : Continuous fun p => (g p : X.S) := continuous_subtype_val.comp g.continuous
  have key : ∀ r₀ ∈ Icc (-1 : ℝ) 1, ∀ L : Filter ℝ, L ≤ 𝓝 r₀ → ∀ t₀, Tendsto (fun p : Ioo (-1 : ℝ) 1 × S¹ => B.u (g p))
      (comap ((↑) : Ioo (-1 : ℝ) 1 → ℝ) L ×ˢ 𝓝 t₀) (𝓝 (h (0, r₀, t₀))) := fun r₀ hr₀ L hL t₀ => by
    simp_rw [← hu]
    refine (hh (0, r₀, t₀) ⟨left_mem_Icc.2 zero_le_one, hr₀, mem_univ _⟩).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun p =>
      ⟨left_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self p.1.2, mem_univ _⟩⟩
    exact tendsto_const_nhds.prodMk_nhds (((tendsto_comap.mono_right hL).comp tendsto_fst).prodMk_nhds tendsto_snd)
  have hprod : ∀ L : Filter ℝ, comap ((↑) : Ioo (-1 : ℝ) 1 → ℝ) L ×ˢ (⊤ : Filter S¹) =
      comap (fun p : Ioo (-1 : ℝ) 1 × S¹ => (p.1 : ℝ)) L := fun L => by
    rw [prod_top, comap_comap]; rfl
  obtain ⟨c, τ, h1⟩ := (hB.end_read (by omega) hδ hδ' hP hφ hγ).1 hz
  obtain ⟨c', τ', h1'⟩ := (hB.end_read (by omega) hδ hδ' (ho ▸ hP) hφ' hγ).2 hz'
  constructor
  · refine h1.hasDegree hk (Or.inl rfl) hφ (θ := θ 0) hgc (by rw [hprod]; exact hg) (fun p hp => (g p).2.2 (Or.inl hp)) (fun t₀ => ?_)
      (by norm_num)
    rw [← (hθ 0 (left_mem_Icc.2 zero_le_one) t₀).1]
    exact key 1 (by norm_num) _ nhdsWithin_le_nhds t₀
  · refine h1'.hasDegree hk (Or.inr rfl) hφ' (θ := θ' 0) hgc (by rw [hprod]; exact hg') (fun p hp => (g p).2.2 (Or.inr hp))
      (fun t₀ => ?_) (by norm_num)
    rw [← (hθ 0 (left_mem_Icc.2 zero_le_one) t₀).2]
    exact key (-1) (by norm_num) _ nhdsWithin_le_nhds t₀

end BuildingData

end SFT
