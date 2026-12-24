import SFT.Building.ComponentSurface
import SFT.Building.SphereSurface
import GWMemoir.General.StabilizationSphere
import GWMemoir.P1Inp30
import GWMemoir.P1Hc3

/-!
# Automorphisms of trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.2 and §3.3: the automorphism groups of buildings are finite. On a
trivial cylinder this is a consequence of the asymptotics.

* `exists_mul_of_fix`: an automorphism of the sphere which fixes `0` and `∞` is a multiplication.
* **`NodedSurface.exists_cylChart`**: let `C` be a component which is a sphere, `z ≠ z'` on `C`. There is a holomorphic chart `φ : C ∖ {z'} → ℂ`
  with `φ(z) = 0`, onto `ℂ`, in which every automorphism of the surface which fixes `z` and `z'` is a multiplication.
* **`mul_eq_of_end`**: if such an automorphism preserves `(a, u)` near a positive puncture `z` with an orbit of covering number `k`, then
  the multiplier `μ` satisfies `μ^k = 1`.
* **`BuildingData.IsBuilding.finite_trivialCyl`**: a set of automorphisms of the surface which preserve `(a, u)` and the two punctures of a
  trivial cylinder has at most `k` restrictions to it, `k` the covering number.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Automorphisms with two fixed points -/

theorem negPt2_eq_zeroS : (-GWMemoir.pt 2 : S2) = zeroS := by
  have h1 : (-GWMemoir.pt 2 : S2) ∈ zetaS.source := by
    rw [mem_zetaS_source]; exact fun h => nodeSa_pt2_ne_neg h.symm
  rw [zeroS, ← show zetaS (-GWMemoir.pt 2) = 0 from nodeSa_sig_neg_pt2, zetaS.left_inv h1]

/-- **An automorphism of the sphere which fixes `0` and `∞` is a multiplication.** -/
theorem exists_mul_of_fix (Φ : HolAutS2) (h0 : Φ.φ zeroS = zeroS) (h1 : Φ.φ inftyS = inftyS) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w, Φ.φ (etaS.symm w) = etaS.symm (μ * w) := by
  obtain ⟨μ, hμ, h⟩ := p1iny_frac Φ h1
  have h2 : Φ.ψ (-GWMemoir.pt 2) = -GWMemoir.pt 2 := by
    rw [negPt2_eq_zeroS]
    conv_lhs => rw [← h0, Φ.left]
  refine ⟨μ, hμ, fun w => ?_⟩
  have h3 := h w
  rw [h2, nodeSa_sig_neg_pt2, zero_mul, sub_zero, div_one] at h3
  exact h3 one_ne_zero

theorem expPolar_add_eq (p q : ℝ × ℝ) : expPolar (p + q) = expPolar p * expPolar q := by
  simp only [expPolar, Prod.fst_add, Prod.snd_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

namespace NodedSurface

variable {X : NodedSurface} {x z z' : X.S}

/-- A parametrization of a component composed with an automorphism which preserves the component. -/
theorem par_comp_iso [Nonempty X.S] {g : S2 → X.S} (hg : P1soPar X.conn x g) (f : X.Iso X)
    (hf : f.φ x ∈ connectedComponent x) : P1soPar X.conn x fun s => f.φ (g s) := by
  have hch : ∀ s v, p1soDg X.conn (fun s => f.φ (g s)) s v = f.D (g s) (p1soDg X.conn g s v) := fun s v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (mfderiv_comp s (f.mdiff (g s)) ((hg.smooth s).mdifferentiableAt (by simp)))
  have hr : (range g : Set X.S) = connectedComponent x := hg.range_eq
  refine ⟨f.φ.contMDiff.comp hg.smooth, f.injective.comp hg.inj, ?_, fun s v w h => ?_, fun s v => ?_⟩
  · change range (f.φ ∘ g) = connectedComponent x
    refine (range_comp f.φ g).trans ((congrArg (f.φ '' ·) hr).trans ?_)
    conv_lhs => rw [← preimage_connectedComponent f x]
    rw [image_preimage_eq _ f.surjective, ← connectedComponent_eq hf]
  · rw [hch, hch] at h
    exact hg.dinj s (f.D_injective _ h)
  · rw [hch, hch, hg.holo]
    exact f.D_J _ _

/-- **The coordinate of a sphere with two marked points**: every automorphism which fixes both points is a multiplication in it. -/
theorem exists_cylChart (hs : SimplyConnectedSpace (connectedComponent x)) (hz : z ∈ connectedComponent x)
    (hz' : z' ∈ connectedComponent x) (hne : z ≠ z') : ∃ φ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ z ∧ φ.target = univ ∧
      φ.source = connectedComponent x \ {z'} ∧ ∀ f : X.Iso X, f.φ z = z → f.φ z' = z' →
        ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w, f.φ (φ.symm w) = φ.symm (μ * w) := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := x) hs
  obtain ⟨g, hg, hg1, hg2⟩ := exists_spherePar_two hg₀ hne hz hz'
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_sphereChart hg holChart_etaS
  have hzφ : z ∈ φ.source := by rw [h3, ← hg1]; exact ⟨_, inftyS_mem_etaS, rfl⟩
  have hz0 : φ z = 0 := by rw [← hg1, h5 _ inftyS_mem_etaS, etaS_inftyS]
  refine ⟨φ, h1.isHolChart hzφ hz0, h2, ?_, fun f hf hf' => ?_⟩
  · have hr : (range g : Set X.S) = connectedComponent x := hg.range_eq
    rw [← hr, ← hg2]
    refine h3.trans ?_
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_range_self s, fun h => mem_etaS_source.1 hs (hg.inj h)⟩
    · rintro ⟨⟨s, rfl⟩, h⟩
      exact ⟨s, mem_etaS_source.2 fun hs => h (congrArg g hs), rfl⟩
  · have hfx : f.φ x ∈ connectedComponent x := by
      have h6 : z ∈ f.φ ⁻¹' connectedComponent (f.φ x) := by rwa [preimage_connectedComponent]
      rw [mem_preimage, hf] at h6
      rw [connectedComponent_eq hz, ← connectedComponent_eq h6]
      exact mem_connectedComponent
    obtain ⟨Φ, hΦ⟩ := p1hc_par_unique (par_comp_iso hg f hfx) hg rfl
    obtain ⟨μ, hμ, h6⟩ := exists_mul_of_fix Φ (hg.inj (by rw [← hΦ, hg2]; exact hf')) (hg.inj (by rw [← hΦ, hg1]; exact hf))
    refine ⟨μ, hμ, fun w => ?_⟩
    have h7 := hΦ (etaS.symm w)
    rw [h6] at h7
    exact (congrArg f.φ (h4 w)).trans (h7.trans (h4 _).symm)

end NodedSurface

/-! ## 2. The multiplier at a puncture -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The multiplier is a root of unity.** Let `(a, u)` be asymptotic to an orbit with covering number `k` at `z`, and let
`(a, u)` be invariant, near `z`, under `w ↦ μ w` in the holomorphic coordinate `φ`. Then `μ^k = 1`. -/
theorem mul_eq_of_end [T2Space Q] {X : NodedSurface} {k : ℕ} {δ ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q}
    {φ : OpenPartialHomeomorph X.S ℂ} {c : ℝ} {γ : EmbeddedLoop E Q} (hk : 3 ≤ k) (hε : IsEndSign ε)
    (h : X.EndRep k δ ε P a u φ c γ) {μ : ℂ} (hμ : μ ≠ 0)
    (hau : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → a (φ.symm (μ * expPolar p)) = a (φ.symm (expPolar p)) ∧
      u (φ.symm (μ * expPolar p)) = u (φ.symm (expPolar p))) : μ ^ P.k = 1 := by
  obtain ⟨s₀, hs₀⟩ := hau
  obtain ⟨σ, τ, rfl⟩ : ∃ σ τ, μ = expPolar (σ, τ) := ⟨(cyl μ).1, (cyl μ).2, (expPolar_cyl hμ).symm⟩
  have hsh : ∀ s : ℝ, s₀ ≤ s → a (X.polar φ (s + σ, τ)) = a (X.polar φ (s, 0)) ∧
      u (X.polar φ (s + σ, τ)) = u (X.polar φ (s, 0)) := fun s hs => by
    have h1 := hs₀ (s, 0) hs
    rw [← expPolar_add_eq] at h1
    have h2 : ((σ, τ) + (s, 0) : ℝ × ℝ) = (s + σ, τ) := by ext <;> simp [add_comm]
    rw [h2] at h1
    exact h1
  have hT : Tendsto (fun s : ℝ => s + σ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  -- the `ℝ`-component
  have hσ : σ = 0 := by
    have h1 := (h.tendsto_a hk τ).comp hT
    have h2 := h.tendsto_a hk 0
    have h3 : Tendsto (fun s : ℝ => ε * P.T * σ) atTop (𝓝 (c - c)) := by
      refine (h2.sub h1).congr' ?_
      filter_upwards [eventually_ge_atTop s₀] with s hs
      simp only [comp_apply, (hsh s hs).1]; ring
    have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
    rw [sub_self] at h4
    have h5 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact ((mul_eq_zero.1 h4.symm).resolve_left (mul_ne_zero h5 P.T_pos.ne'))
  subst hσ
  -- the component in `Q`
  have h1 := (h.tendsto_u hk τ).comp hT
  have h2 := h.tendsto_u hk 0
  have h3 : Tendsto (fun s : ℝ => u (X.polar φ (s, 0))) atTop (𝓝 (γ.1 ((ε * P.k * τ : ℝ) : AddCircle (1 : ℝ)))) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact (hsh s hs).2
  have h4 := γ.2.inj (tendsto_nhds_unique h3 h2)
  rw [mul_zero] at h4
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h4
  have h5 : (P.k : ℝ) * τ = (ε * m : ℝ) := by
    have h6 : ε * (P.k * τ) = m := by rw [← mul_assoc, ← hm]; simp
    rw [← h6, ← mul_assoc, hε.mul_self, one_mul]
  have h7 : ∃ m' : ℤ, (P.k : ℝ) * τ = m' := by
    rcases hε with rfl | rfl
    · exact ⟨m, by simpa using h5⟩
    · exact ⟨-m, by simpa using h5⟩
  obtain ⟨m', hm'⟩ := h7
  rw [expPolar, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨-m', ?_⟩
  have h8 : (P.k : ℂ) * (τ : ℂ) = (m' : ℂ) := by exact_mod_cast hm'
  push_cast
  linear_combination (-2 * Real.pi * Complex.I) * h8

/-! ## 3. Trivial cylinders -/

namespace BuildingData

variable {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- No puncture is both positive and negative. -/
theorem IsBuilding.disjoint_punct (h : B.IsBuilding k δ) : Disjoint B.posAll B.negAll := by
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases hz with hz | ⟨w, hw⟩ <;> rcases hz' with hz' | ⟨v, hv⟩
  · exact disjoint_left.1 h.neg_pos hz' hz
  · exact disjoint_left.1 h.free_nodal (Or.inr hz) hv.mem_nodalPts.2
  · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inl hz')) hw.mem_nodalPts.1
  · have h1 := X.disjoint _ hw.1 _ hv.1 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h2 := hw.2
    have h3 := hv.2
    rcases Sym2.eq_iff.1 h1 with ⟨e1, e2⟩ | ⟨-, e2⟩
    · rw [e1] at h2; rw [e2, e1] at h2; omega
    · rw [e2] at h2; omega

/-- **The symmetries of a trivial cylinder.** Automorphisms of the surface which preserve the component of `x`, the positive and the
negative punctures, and the map `(a, u)` on this component, have at most `k` restrictions to a trivial cylinder with covering number `k`. -/
theorem IsBuilding.finite_trivialCyl [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o)
    (hδ' : ∀ o, δ o < 2 * Real.pi) {x : X.S} (hx : B.IsTrivialCyl x) {A : Set (X.Iso X)}
    (hC : ∀ f ∈ A, f.φ x ∈ connectedComponent x) (hp : ∀ f ∈ A, ∀ y ∈ B.posAll, f.φ y ∈ B.posAll)
    (hn : ∀ f ∈ A, ∀ y ∈ B.negAll, f.φ y ∈ B.negAll)
    (hau : ∀ f ∈ A, ∀ y ∈ connectedComponent x, y ∉ B.punct → B.a (f.φ y) = B.a y ∧ B.u (f.φ y) = B.u y) :
    ∃ P : orbits H, (∃ z ∈ B.posAll ∩ connectedComponent x, B.orbit z = some P) ∧
      ((fun f : X.Iso X => (connectedComponent x).domRestrict f.φ) '' A).Finite ∧
      ((fun f : X.Iso X => (connectedComponent x).domRestrict f.φ) '' A).ncard ≤ P.1.k := by
  classical
  obtain ⟨hs, z, hz, z', hz', hne, hsp, -, P, hP, γ, hγ, -⟩ := hx
  have hzC : z ∈ connectedComponent x := (hsp.symm ▸ Or.inl rfl : z ∈ B.special ∩ connectedComponent x).2
  have hzC' : z' ∈ connectedComponent x := (hsp.symm ▸ Or.inr rfl : z' ∈ B.special ∩ connectedComponent x).2
  have hCC : ∀ f ∈ A, ∀ y ∈ connectedComponent x, f.φ y ∈ connectedComponent x := fun f hf y hy => by
    rw [← preimage_connectedComponent f, mem_preimage, ← connectedComponent_eq (hC f hf)] at hy
    exact hy
  have hfz : ∀ f ∈ A, f.φ z = z := fun f hf => by
    have h1 : f.φ z ∈ B.special ∩ connectedComponent x := ⟨punct_subset_special (Or.inl (hp f hf z hz)), hCC f hf z hzC⟩
    rw [hsp] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ hp f hf z hz) (disjoint_right.1 h.disjoint_punct hz')
  have hfz' : ∀ f ∈ A, f.φ z' = z' := fun f hf => by
    have h1 : f.φ z' ∈ B.special ∩ connectedComponent x := ⟨punct_subset_special (Or.inr (hn f hf z' hz')), hCC f hf z' hzC'⟩
    rw [hsp] at h1
    rcases h1 with h1 | h1
    · exact absurd (h1 ▸ hn f hf z' hz') (disjoint_left.1 h.disjoint_punct hz)
    · exact h1
  obtain ⟨φ, hφ, hφt, hφs, hmul⟩ := NodedSurface.exists_cylChart hs hzC hzC' hne
  obtain ⟨c, θ, hr⟩ := (h.end_read (by omega) hδ hδ' hP hφ hγ).1 hz
  let G : ℂ → connectedComponent x → X.S := fun μ y => if y.1 = z' then z' else φ.symm (μ * φ y.1)
  have hsub : (fun f : X.Iso X => (connectedComponent x).domRestrict f.φ) '' A ⊆
      G '' ((Polynomial.nthRootsFinset P.1.k (1 : ℂ) : Finset ℂ) : Set ℂ) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨μ, hμ, h1⟩ := hmul f (hfz f hf) (hfz' f hf)
    refine ⟨μ, ?_, funext fun y => ?_⟩
    · rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (lt_of_lt_of_le one_pos P.1.one_le)]
      refine mul_eq_of_end hk (Or.inl rfl) hr hμ ?_
      obtain ⟨s₀, hs₀⟩ := hφ.exists_polar_mem (h.eventually_punct z)
      refine ⟨s₀, fun p hp' => ?_⟩
      rw [← h1]
      have h3 : φ.symm (expPolar p) ∈ φ.source := φ.map_target (hφt ▸ mem_univ _)
      rw [hφs] at h3
      exact hau f hf _ h3.1 (hs₀ p hp').2.1
    · by_cases hy : y.1 = z'
      · simp only [G, if_pos hy]
        exact ((congrArg f.φ hy).trans (hfz' f hf)).symm
      · have h2 : y.1 ∈ φ.source := by rw [hφs]; exact ⟨y.2, hy⟩
        simp only [G, if_neg hy]
        rw [← h1, φ.left_inv h2]; rfl
  refine ⟨P, ⟨z, ⟨hz, hzC⟩, hP⟩, ((Finset.finite_toSet _).image G).subset hsub, ?_⟩
  refine (ncard_le_ncard hsub ((Finset.finite_toSet _).image G)).trans ((ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

end BuildingData

end SFT
