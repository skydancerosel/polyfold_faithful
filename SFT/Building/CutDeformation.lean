import SFT.Building.RestrictFamily
import SFT.Building.StraightenPieceGerm

/-!
# The deformations of a surface which is cut into pieces

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definition 2.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

A noded surface `X` is cut at some of its nodal pairs into the surfaces `Z_b`. The nodal points at which it is cut are special points of the pieces.

* `IsCut.pieceEmb`: the embeddings `f_b : Z_b → X`.
* **`IsCut.bijective_pullH`**: `H¹(X) → ∏ H¹(Z_b)`, `a ↦ (f_b^* a)_b`, is bijective, if the special points of `Z_b` are those of `X` in `Z_b`.
* `IsNatural.eq_of_J`: for a natural deformation `j(v) = j(v')` only if `v = v'`.
* **`IsCut.bijective_of_natural`**: linear maps `λ_b` of the parameters of natural deformations, such that `f_b` is holomorphic from `j_b(λ_b v)` to `j(v)` for `v` near `0`, are together bijective; so `v ↦ (λ_b v)_b` is an
  isomorphism of the spaces of parameters. This applies to the maps of `BuildingFamily.IsNat.exists_restriction`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Complex
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

/-! ## 1. The cohomology -/

section Cohomology

variable {X : NodalSurface 0} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → X.S}

/-- The embedding of a piece. -/
def IsCut.pieceEmb (hκ : IsCut X Z κ) (b : K) : HolEmb (Z b).j X.j := HolEmb.ofIsEmb (hκ.isEmb b) (Z b).nonempty.some

theorem IsCut.pieceEmb_apply (hκ : IsCut X Z κ) (b : K) (p : (Z b).S) : (hκ.pieceEmb b).f p = κ ⟨b, p⟩ := rfl

variable {k : AlmostComplexStructure E2 X.S} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} (e : ∀ b, HolEmb (k' b) k)

theorem isClosed_range_emb (b : K) : IsClosed (range (e b).f) := (isCompact_range (e b).smooth.continuous).isClosed

theorem omega_ext_pieces (hs : ∀ x, ∃ b y, (e b).f y = x) {A B : Omega01 k} (h : ∀ b, (e b).pullΩ A = (e b).pullΩ B) : A = B := Omega01.ext fun x v => by
  obtain ⟨b, y, rfl⟩ := hs x
  obtain ⟨w, rfl⟩ : ∃ w, tf (e b).f y w = v := ⟨_, (e b).tf_tg y v⟩
  rw [← (e b).tf_pullΩ, ← (e b).tf_pullΩ, h b]

theorem pull_ext_ne (hd : ∀ b b' y y', (e b).f y = (e b').f y' → b = b') {b b' : K} (h : b ≠ b') (A : Omega01 (k' b)) : (e b').pullΩ ((e b).extΩ (isClosed_range_emb e b) A) = 0 := Omega01.ext fun y v => by
  rw [(e b').pullΩ_eq_zero ((e b).extΩ_off _ A fun ⟨z, hz⟩ => h (hd _ _ _ _ hz))]; rfl

/-- **`a ↦ (f_b^* a)_b` is bijective in `H¹`**, for embeddings `f_b` with disjoint images which cover `X`. -/
theorem bijective_pullH (hs : ∀ x, ∃ b y, (e b).f y = x) (hd : ∀ b b' y y', (e b).f y = (e b').f y' → b = b') {P : Set X.S} {P' : ∀ b, Set (Z b).S} (hP : ∀ b, (e b).f ⁻¹' P = P' b)
    (hP' : ∀ b, MapsTo (e b).f (P' b) P) : Bijective fun (a : General.H1 k P) (b : K) => (e b).pullH (hP' b) a := by
  classical
  have := Fintype.ofFinite K
  have hsum : ∀ (A : ∀ b, Omega01 (k' b)) b, (e b).pullΩ (∑ b', (e b').extΩ (isClosed_range_emb e b') (A b')) = A b := fun A b => by
    rw [map_sum, Finset.sum_eq_single b (fun b' _ h => pull_ext_ne e hd h _) (fun h => absurd (Finset.mem_univ b) h), HolEmb.pull_extΩ]
  refine ⟨fun a a' h => ?_, fun a => ?_⟩
  · rw [← sub_eq_zero]
    have h1 : ∀ b, (e b).pullH (hP' b) (a - a') = 0 := fun b => by rw [map_sub]; exact sub_eq_zero.2 (congrFun h b)
    obtain ⟨A, hA⟩ := Submodule.mkQ_surjective _ (a - a')
    rw [← hA] at h1 ⊢
    have h2 : ∀ b, (e b).extΩ (isClosed_range_emb e b) ((e b).pullΩ A) ∈ imDbar k P := fun b => by
      obtain ⟨ξ, hξ, h3⟩ := General.H1.mk_eq_zero.1 (h1 b)
      obtain ⟨η, hη, h4, h5⟩ := (e b).exists_extV (isClosed_range_emb e b) (Z := P) (by rw [hP b]; exact hξ)
      exact ⟨η, hη, (e b).isDbar_ext _ hη.1 h4 h5 h3⟩
    have h3 : A = ∑ b, (e b).extΩ (isClosed_range_emb e b) ((e b).pullΩ A) := omega_ext_pieces e hs fun b => (hsum (fun b => (e b).pullΩ A) b).symm
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [h3]
    exact Submodule.sum_mem _ fun b _ => h2 b
  · choose A hA using fun b => Submodule.mkQ_surjective _ (a b)
    exact ⟨General.H1.mk _ _ (∑ b', (e b').extΩ (isClosed_range_emb e b') (A b')), funext fun b => (congrArg (General.H1.mk (k' b) (P' b)) (hsum A b)).trans (hA b)⟩

/-- **The same for the pieces of a surface which is cut.** -/
theorem IsCut.bijective_pullH (hκ : IsCut X Z κ) {P : Set X.S} {P' : ∀ b, Set (Z b).S} (hP : ∀ b p, κ ⟨b, p⟩ ∈ P ↔ p ∈ P' b) :
    Bijective fun (a : General.H1 X.j P) (b : K) => (hκ.pieceEmb b).pullH (Z := P) (Z' := P' b) (fun p h => (hP b p).2 h) a := by
  refine SFT.bijective_pullH hκ.pieceEmb (fun x => ?_) (fun b b' y y' h => congrArg Sigma.fst (hκ.emb.injective h)) (fun b => ext fun p => hP b p) _
  obtain ⟨⟨b, y⟩, rfl⟩ := hκ.surj x
  exact ⟨b, y, rfl⟩

end Cohomology

/-! ## 2. The parameters -/

section Parameters

variable {L L' : Type}

/-- `J' = (1 + a) J (1 + a)⁻¹` determines `a`, if `a J = -J a`. -/
theorem eq_of_cay_eq {J a b : E2 →L[ℝ] E2} (hJ : J * J = -1) (h1 : IsUnit (1 + a)) (h2 : IsUnit (1 + b)) (ha : a * J = -(J * a)) (hb : b * J = -(J * b)) (h : cay J a = cay J b) : a = b := by
  have key : ∀ {c : E2 →L[ℝ] E2}, IsUnit (1 + c) → c * J = -(J * c) → (J + cay J c) * (1 + c) = 2 * J := fun {c} hc hcJ => by
    have e1 : cay J c * (1 + c) = (1 + c) * J := by rw [cay, mul_assoc, Ring.inverse_mul_cancel _ hc, mul_one]
    rw [add_mul, e1, add_mul, hcJ]; noncomm_ring
  have e1 := key h1 ha
  have e2 := key h2 hb
  rw [← h] at e2
  -- `J + J'` has a left inverse
  have e3 : Injective (J + cay J a) := by
    refine (LinearMap.injective_iff_surjective (f := (J + cay J a).toLinearMap)).2 fun w => ?_
    refine ⟨(1 + a) (-(1 / 2 : ℝ) • J w), ?_⟩
    have e4 := congrArg (fun T : E2 →L[ℝ] E2 => T (-(1 / 2 : ℝ) • J w)) e1
    have e5 : J (J w) = -w := congrArg (fun T : E2 →L[ℝ] E2 => T w) hJ
    refine e4.trans ?_
    change (2 : E2 →L[ℝ] E2) (J (-(1 / 2 : ℝ) • J w)) = w
    rw [map_smul, e5, show (2 : E2 →L[ℝ] E2) = 1 + 1 from (one_add_one_eq_two).symm]
    change -(1 / 2 : ℝ) • -w + -(1 / 2 : ℝ) • -w = w
    module
  refine add_left_cancel (a := (1 : E2 →L[ℝ] E2)) (ContinuousLinearMap.ext fun w => e3 ?_)
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T w) e1).trans (congrArg (fun T : E2 →L[ℝ] E2 => T w) e2).symm

/-- **The structure `j(v)` of a natural deformation determines `v`.** -/
theorem IsNatural.eq_of_J {β : MarkedSurface L} {𝔡 : GoodDeformation β} (h : IsNatural 𝔡) (hα : β.Admissible) (hst : ∀ C, (piece β C).IsStable) {v v' : 𝔡.E} (hv : v ∈ 𝔡.V) (hv' : v' ∈ 𝔡.V) (hJ : ∀ x, (𝔡.j v).J x = (𝔡.j v').J x) : v = v' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g1, e1⟩ := he v hv
  obtain ⟨g2, e2⟩ := he v' hv'
  have h1 : natT e v = natT e v' := Omega01.ext fun x w => by
    have h2 := hJ x
    rw [e1, e2, famJ_J g1, famJ_J g2] at h2
    have h3 : ∀ A : Omega01 β.X.j, A.val x * β.X.j.J x = -(β.X.j.J x * A.val x) := fun A => ContinuousLinearMap.ext fun w => A.anti x w
    exact congrArg (fun T : E2 →L[ℝ] E2 => T w) (eq_of_cay_eq (β.X.j.sq x) (g1 x) (g2 x) (h3 _) (h3 _) h2)
  have h2 : natS β (e v) = natS β (e v') := by
    have h3 := congrArg (fun A : Omega01 β.X.j => (-(2 * I) : ℂ) • A) h1
    simp only [natT, halfI_smul] at h3
    exact h3
  refine e.injective ?_
  rw [← mk_natS hα hst (e v), h2, mk_natS hα hst]

variable {α : MarkedSurface L} {K : Type} [Finite K] {β : K → MarkedSurface L'} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S}

/-- **The parameters of the pieces are linear coordinates for the parameters of the surface.** Let `𝔡`, `𝔡_b` be natural deformations of `α` and of its pieces, whose special points are those of `α`. If `λ_b` are linear maps such that `f_b` is
holomorphic from `j_b(λ_b v)` to `j(v)` for `v` near `0`, then `v ↦ (λ_b v)_b` is bijective. -/
theorem IsCut.bijective_of_natural (hκ : IsCut α.X (fun b => (β b).X) κ) (hZ : ∀ b p, κ ⟨b, p⟩ ∈ α.Z ↔ p ∈ (β b).Z) {𝔡 : GoodDeformation α} {𝔡' : ∀ b, GoodDeformation (β b)} (h : IsNatural 𝔡) (h' : ∀ b, IsNatural (𝔡' b))
    (hα : ∀ b, (β b).Admissible) (hst : ∀ b C, (piece (β b) C).IsStable) (lam : ∀ b, 𝔡.E →L[ℂ] (𝔡' b).E)
    (hlam : ∀ᶠ v in 𝓝 (0 : 𝔡.E), ∀ b p, Intertwines ((𝔡' b).j (lam b v)) (𝔡.j v) (fun p => κ ⟨b, p⟩) p) : Bijective fun v b => lam b v := by
  have hm : ∀ b, MapsTo (hκ.pieceEmb b).f (β b).Z α.Z := fun b p hp => (hZ b p).2 hp
  obtain ⟨e, he⟩ := h
  have h'' := h'
  choose e' he' using h'
  let P : ∀ b, 𝔡.E →L[ℂ] (𝔡' b).E := fun b => resE e (e' b) (hκ.pieceEmb b) (hm b)
  have hP' : ∀ b, ∀ v ∈ 𝔡.V, P b v ∈ (𝔡' b).V → ∀ y w, tf (hκ.pieceEmb b).f y (((𝔡' b).j (P b v)).J y w) = (𝔡.j v).J ((hκ.pieceEmb b).f y) (tf (hκ.pieceEmb b).f y w) := fun b v hv hv' y w => by
    rw [(he v hv).2, (he' b _ hv').2]
    exact famJ_pull (hκ.pieceEmb b) (natT_pull (show (hκ.pieceEmb b).f ⁻¹' α.Z = (β b).Z from Set.ext fun p => hZ b p) (hm b) v) (he v hv).1 y w
  -- the given maps are these maps
  have key : ∀ b, lam b = P b := fun b => by
    have a1 : ∀ᶠ v in 𝓝 (0 : 𝔡.E), lam b v = P b v := by
      have b1 : ∀ T : 𝔡.E →L[ℂ] (𝔡' b).E, ∀ᶠ v in 𝓝 (0 : 𝔡.E), T v ∈ (𝔡' b).V := fun T =>
        T.continuous.continuousAt.eventually ((𝔡' b).isOpen_V.mem_nhds (by rw [map_zero]; exact (𝔡' b).zero_mem))
      filter_upwards [hlam, b1 (lam b), b1 (P b), 𝔡.isOpen_V.mem_nhds 𝔡.zero_mem] with v c1 c2 c3 c4
      refine (h'' b).eq_of_J (hα b) (hst b) c2 c3 fun y => ContinuousLinearMap.ext fun w => (hκ.pieceEmb b).tf_inj y ?_
      obtain ⟨T, d1, d2⟩ := c1 b y
      have d3 : tf (hκ.pieceEmb b).f y = T := d1.mfderiv
      rw [hP' b v c4 c3 y w, d3]
      exact d2 w
    refine ContinuousLinearMap.ext fun v => ?_
    -- a linear map which vanishes near `0` is `0`
    have a2 : ∀ᶠ t : ℝ in 𝓝 0, lam b ((t : ℂ) • v) = P b ((t : ℂ) • v) := by
      have a3 : Tendsto (fun t : ℝ => (t : ℂ) • v) (𝓝 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => (t : ℂ) • v := by fun_prop
        simpa using this.tendsto 0
      exact a3.eventually a1
    obtain ⟨t, ht, ht0⟩ := ((a2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    rw [map_smul, map_smul] at ht
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 ht0) ht
  have hb := hκ.bijective_pullH (P := α.Z) (P' := fun b => (β b).Z) hZ
  have hP : ∀ b v, e' b (lam b v) = (hκ.pieceEmb b).pullH (hm b) (e v) := fun b v => by rw [key b]; exact resE_spec e (e' b) _ (hm b) v
  refine ⟨fun v v' hv => e.injective (hb.1 (funext fun b => ?_)), fun u => ?_⟩
  · exact (hP b v).symm.trans ((congrArg (e' b) (congrFun hv b)).trans (hP b v'))
  · obtain ⟨a, ha⟩ := hb.2 fun b => e' b (u b)
    refine ⟨e.symm a, funext fun b => (e' b).injective ?_⟩
    change e' b (lam b (e.symm a)) = e' b (u b)
    rw [hP, e.apply_symm_apply]
    exact congrFun ha b

end Parameters

end SFT
