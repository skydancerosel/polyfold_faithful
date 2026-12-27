import SFT.Building.IndexOrbitFormula
import SFT.Building.BuildingTower

/-!
# The number `c₁` and the trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1.

* **`mapChern_congr`**: `c₁` depends only on the loops of the operator in the frames at the punctures; **`OrbitData.sum_congr`**: the number `Σ_x ε_x μ(P_x) + 2 c₁` does not depend on the trivializations `ψ_x`.
* `cylA`, `cylU`: the trivial cylinder `(s, t) ↦ (T s, γ(k t))` on the sphere with the punctures `0`, `∞`; `isSmoothCylMap_cyl`, `exists_orbitData_cyl`.
* **`index_cyl`**: the formula applies to the trivial cylinder over every periodic orbit with one marked point: `ind = 2 c₁ + 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-! ## 1. The number `c₁` -/

section Chern

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

open EndSystem.EndBundle in
/-- The index determines `Σ_x cz(S_x - ε) + 2 c₁`. -/
theorem sum_czE_congr [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) (𝓕 𝓕' : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u)) {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w 1 x) :
    ∑ x, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε + 2 * mapChern 𝒜 h 𝓕 hc = ∑ x, czE (𝓕'.Φ x).J₀ (𝓕'.Φ x).loop ε + 2 * mapChern 𝒜 h 𝓕' hc := by
  obtain ⟨D, hD⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (le_refl 2)
  have h1 := (index_mapBundle_of_punctures 𝒜 h 𝓕 hc 0 hD hε hε').2
  have h2 := (index_mapBundle_of_punctures 𝒜 h 𝓕' hc 0 hD hε hε').2
  linarith

/-- The weights leave room for a common `ε`. -/
lemma exists_eps (W : EndSystem X) (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ W.Γ, ε < W.w m x := by
  have := W.finite.to_subtype
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : W.Γ, ε < W.w m x := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (W.w_pos m x))
  obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, fun x hx => h2 ⟨x, hx⟩⟩

open EndSystem.EndBundle in
/-- **`c₁` depends only on the loops of the operator in the frames.** -/
theorem mapChern_congr [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) (𝓕 𝓕' : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u))
    (he : ∀ x, ∀ ε, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε = czE (𝓕'.Φ x).J₀ (𝓕'.Φ x).loop ε) : mapChern 𝒜 h 𝓕 hc = mapChern 𝒜 h 𝓕' hc := by
  obtain ⟨ε, h1, h2⟩ := exists_eps W 1
  have h3 := sum_czE_congr 𝒜 h hc 𝓕 𝓕' h1 h2
  rw [Finset.sum_congr rfl fun x _ => he x ε] at h3
  linarith

/-- **`Σ_x ε_x μ(P_x) + 2 c₁` does not depend on the trivializations.** -/
theorem OrbitData.sum_congr [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) (𝒪 𝒪' : OrbitData W J a u) :
    ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chern 𝒜 h hc = ∑ x, 𝒪'.sgn x * 𝒪'.mu x + 2 * 𝒪'.chern 𝒜 h hc := by
  obtain ⟨ε, h1, h2⟩ := exists_eps W 1
  have h3 := sum_czE_congr 𝒜 h hc (𝒪.frames 𝒜 h) (𝒪'.frames 𝒜 h) h1 h2
  rw [Finset.sum_congr rfl fun x _ => 𝒪.czE_frames 𝒜 h x h1 (h2 x x.2), Finset.sum_congr rfl fun x _ => 𝒪'.czE_frames 𝒜 h x h1 (h2 x x.2), Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h3
  rw [OrbitData.chern, OrbitData.chern]
  linarith

end Chern

/-! ## 2. The trivial cylinder -/

section Cylinder

/-- The punctures `0`, `∞` on the sphere, with the weights `δ_m`. -/
def cylSys (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ m, δ m < 2 * Real.pi) : EndSystem (spheres Unit) where
  Γ := {sp () zeroS, sp () inftyS}
  D := ∅
  finite := Set.toFinite _
  sub := empty_subset _
  disj := fun _ h => h.elim
  w m _ := δ m
  pos _ := h0
  mono _ := hmono
  lt m _ := hlt m

variable (P : PeriodicOrbit E Q) (γ : EmbeddedLoop E Q)

/-- `a = T s`. -/
def cylA (x : (spheres Unit).S) : ℝ := P.T * (cyl (zetaS x.2)).1

/-- `u = γ(k t)`. -/
def cylU (x : (spheres Unit).S) : Q := coverCurve γ P.k (cyl (zetaS x.2)).2

lemma cylA_sp (p : S2) : cylA P (sp () p) = P.T * (cyl (zetaS p)).1 := rfl

lemma cylU_sp (p : S2) : cylU P γ (sp () p) = coverCurve γ P.k (cyl (zetaS p)).2 := rfl

variable {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {hlt : ∀ m, δ m < 2 * Real.pi}

lemma cyl_velo {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ε t : ℝ) :
    ((ε * P.T, 0) : ℝ × E) + J.Jtilde (γ.1 ((ε * P.k * t : ℝ) : S¹)) (0, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1) = 0 := by
  have e1 := (hP γ hγ (ε * P.k * t) (mem_univ _)).hasMFDerivAt univ_mem
  have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ε * P.k * t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (ε * (P.k : ℝ))) := by
    have := ((hasDerivAt_id t).const_mul (ε * (P.k : ℝ))).hasFDerivAt
    rw [mul_one] at this
    exact this.hasMFDerivAt
  have e3 := (e1.comp t e2).mfderiv
  have e4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1 = (ε * P.T) • H.reeb (γ.1 ((ε * P.k * t : ℝ) : S¹)) := by
    refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) e3).trans ?_
    change ((1 : ℝ) • (ε * P.k : ℝ)) • P.minPeriod • H.reeb (γ.1 ((ε * P.k * t : ℝ) : S¹)) = _
    rw [one_smul, smul_smul, mul_assoc, P.k_mul_minPeriod]
  have e5 := J.toCylJ.apply_reeb (γ.1 ((ε * P.k * t : ℝ) : S¹))
  rw [e4, show ((0 : ℝ), (ε * P.T) • H.reeb (γ.1 ((ε * P.k * t : ℝ) : S¹))) = (ε * P.T) • ((0 : ℝ), H.reeb (γ.1 ((ε * P.k * t : ℝ) : S¹))) by simp, map_smul]
  refine (congrArg (fun v => ((ε * P.T, 0) : ℝ × E) + (ε * P.T) • v) e5).trans ?_
  ext <;> simp

variable {P γ}

local notation "Wc" => cylSys δ h0 hmono hlt

lemma cyl_end_pos (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) : CylEndAt Wc J.Jtilde (cylA P) (cylU P γ) (sp () zeroS) (liftChart (I := Unit) () zetaS) (1 * P.T) 0 fun t => γ.1 ((1 * P.k * t : ℝ) : S¹) := by
  have ha : ∀ p : ℝ × ℝ, cylA P ((spheres Unit).polar (liftChart (I := Unit) () zetaS) p) - (1 * P.T * p.1 + 0) = 0 := fun p => by
    rw [polar_zeta, cylA_sp, zetaS_symm_apply, cyl_expPolar_fst]; ring
  have hu : ∀ p : ℝ × ℝ, cylU P γ ((spheres Unit).polar (liftChart (I := Unit) () zetaS) p) = γ.1 ((1 * P.k * p.2 : ℝ) : S¹) := fun p => by
    rw [polar_zeta, cylU_sp, zetaS_symm_apply, per_cyl (G := fun q => coverCurve γ P.k q.2) (fun _ _ => coverCurve_add_one _ _ _), one_mul, coverCurve]
  have hs : IsEndSign (1 : ℝ) := Or.inl rfl
  have hper : ∀ t : ℝ, γ.1 ((1 * P.k * (t + 1) : ℝ) : S¹) = γ.1 ((1 * P.k * t : ℝ) : S¹) := fun t => by rw [hs.coe_add_one]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => γ.1 ((1 * P.k * t : ℝ) : S¹) := γ.2.smooth.comp (g := fun t : ℝ => γ.1 (t : S¹)) (f := fun t : ℝ => 1 * P.k * t) (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨(isPolar_zeta (I := Unit) () 0).1, hsm, hper, cyl_velo hP hγ 1, fun k m => ?_, fun f _ k m => ?_⟩
  · simp only [ha]; exact EndSystem.p1WiEnd_zero ((Wc).w_nonneg m _)
  · simp only [hu, sub_self]; exact EndSystem.p1WiEnd_zero ((Wc).w_nonneg m _)

lemma cyl_end_neg (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) : CylEndAt Wc J.Jtilde (cylA P) (cylU P γ) (sp () inftyS) (liftChart (I := Unit) () etaS) (-1 * P.T) 0 fun t => γ.1 ((-1 * P.k * t : ℝ) : S¹) := by
  have ha : ∀ p : ℝ × ℝ, cylA P ((spheres Unit).polar (liftChart (I := Unit) () etaS) p) - (-1 * P.T * p.1 + 0) = 0 := fun p => by
    rw [polar_eta, cylA_sp, zetaS_symm_apply, cyl_expPolar_fst, Prod.fst_neg]; ring
  have hu : ∀ p : ℝ × ℝ, cylU P γ ((spheres Unit).polar (liftChart (I := Unit) () etaS) p) = γ.1 ((-1 * P.k * p.2 : ℝ) : S¹) := fun p => by
    rw [polar_eta, cylU_sp, zetaS_symm_apply, per_cyl (G := fun q => coverCurve γ P.k q.2) (fun _ _ => coverCurve_add_one _ _ _), coverCurve, Prod.snd_neg, show (P.k : ℝ) * -p.2 = -1 * P.k * p.2 by ring]
  have hs : IsEndSign (-1 : ℝ) := Or.inr rfl
  have hper : ∀ t : ℝ, γ.1 ((-1 * P.k * (t + 1) : ℝ) : S¹) = γ.1 ((-1 * P.k * t : ℝ) : S¹) := fun t => by rw [hs.coe_add_one]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => γ.1 ((-1 * P.k * t : ℝ) : S¹) := γ.2.smooth.comp (g := fun t : ℝ => γ.1 (t : S¹)) (f := fun t : ℝ => -1 * P.k * t) (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨(isPolar_eta (I := Unit) () 0).1, hsm, hper, cyl_velo hP hγ (-1), fun k m => ?_, fun f _ k m => ?_⟩
  · simp only [ha]; exact EndSystem.p1WiEnd_zero ((Wc).w_nonneg m _)
  · simp only [hu, sub_self]; exact EndSystem.p1WiEnd_zero ((Wc).w_nonneg m _)

lemma cylSys_pts : (Wc).pts = {sp () zeroS, sp () inftyS} := by
  refine subset_antisymm (fun x hx => hx.resolve_right ?_) fun x hx => Or.inl hx
  rintro ⟨p, hp, _⟩; exact hp.elim

/-- The trivial cylinder is a smooth map with cylindrical ends. -/
theorem isSmoothCylMap_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) : (Wc).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ) where
  smooth y hy := by
    rw [cylSys_pts] at hy
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    have h1 : p ≠ zeroS := fun h => hy (Or.inl (by rw [h]))
    have h2 : p ≠ inftyS := fun h => hy (Or.inr (by rw [h]; rfl))
    have hz : p ∈ zetaS.source := mem_zetaS_source.2 h2
    have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (zetaS : S2 → ℂ) p := holChart_zetaS.smooth p hz
    have hn := zetaS_ne_zero hz h1
    refine ⟨(contMDiffAt_sp_iff (I := Unit)).2 ?_, (contMDiffAt_sp_iff (I := Unit)).2 ?_⟩
    · exact contMDiffAt_cyl hs hn (G := fun q => P.T * q.1) (contDiff_const.mul contDiff_fst).contMDiff fun _ _ => rfl
    · exact contMDiffAt_cyl hs hn (G := fun q => coverCurve γ P.k q.2) ((contMDiff_coverCurve γ _).comp contDiff_snd.contMDiff) fun _ _ => coverCurve_add_one _ _ _
  punct x hx := by
    rcases hx with rfl | rfl
    exacts [⟨_, _, _, _, cyl_end_pos hP hγ⟩, ⟨_, _, _, _, cyl_end_neg hP hγ⟩]
  node x hx hΓ := by
    rw [cylSys_pts] at hx
    exact (hΓ hx).elim
  pair _ _ h := h.elim

open Classical in
/-- **The data at the two punctures of the trivial cylinder**, with the same trivialization `ψ` at both ends. -/
theorem exists_orbitData_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (ψ : SpecialCoord J (stdCS (n - 1))) (hψ : ψ.loop = γ.1) :
    ∃ 𝒪 : OrbitData Wc J (cylA P) (cylU P γ), (∀ x, 𝒪.P x = P) ∧ (∀ x, 𝒪.ψ x = ψ) ∧ ∀ x : (Wc).Γ, 𝒪.ε x = if x.1 = sp () zeroS then 1 else -1 := by
  have hne : (sp () inftyS : (spheres Unit).S) ≠ sp () zeroS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2.symm
  refine ⟨{
    φ := fun x => if x.1 = sp () zeroS then liftChart (I := Unit) () zetaS else liftChart (I := Unit) () etaS
    ε := fun x => if x.1 = sp () zeroS then 1 else -1
    c := fun _ => 0
    P := fun _ => P
    γ := fun _ => γ
    end_ := fun ⟨x, hx⟩ => ?_
    ψ := fun _ => ψ
    hψ := fun _ => hψ }, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rcases hx with rfl | rfl
  · simp only [if_true]
    exact ⟨Or.inl rfl, hP, hγ, ha, cyl_end_pos hP hγ⟩
  · simp only [if_neg hne]
    exact ⟨Or.inr rfl, hP, hγ, ha, cyl_end_neg hP hγ⟩

instance : ConnectedSpace (spheres Unit).S := by
  have h1 : Continuous (sp () : S2 → (spheres Unit).S) := continuous_sigmaMk (σ := fun _ : Unit => S2)
  have h2 : Surjective (sp () : S2 → (spheres Unit).S) := fun x => ⟨x.2, rfl⟩
  have : ConnectedSpace S2 := by
    have := p1so_simplyConnected
    infer_instance
  exact h2.connectedSpace h1

lemma genus_sphere : (spheres Unit).genus = 0 := by
  rw [← (spheres Unit).genusOf_component (sp () zeroS) ⟨_, mem_connectedComponent⟩]
  have := simplyConnected_component (I := Unit) () zeroS
  have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent (sp () zeroS : (spheres Unit).S)) ⟨_, mem_connectedComponent⟩))) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup (connectedComponent (sp () zeroS : (spheres Unit).S)) ⟨_, mem_connectedComponent⟩))).subsingleton
  rw [NodalSurface.genusOf, finrank_zero_of_subsingleton]

/-- **The trivial cylinder with one marked point.**  Let `P` be a periodic orbit and `δ_m` admissible weights.  The operator of the trivial cylinder over `P`, with all asymptotic constants and all variations of the
punctures and of the marked point, has the index `2 c₁ + 2`, for the same trivialization at both ends.  All hypotheses of `OrbitData.index_formula` hold; `h` is `isSmoothCylMap_cyl`. -/
theorem index_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (ψ : SpecialCoord J (stdCS (n - 1))) (hψ : ψ.loop = γ.1)
    (h : (Wc).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ)) [Fintype (Wc).Γ] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (𝒪 : OrbitData Wc J (cylA P) (cylU P γ)) (hc : ∀ z : (spheres Unit).S, ∃ x ∈ (Wc).Γ, z ∈ connectedComponent x) (d : ℕ)
      (T : ScOperator ((ScBanach.const (EuclideanSpace ℝ (Fin d))).prod ((ScBanach.const ((Wc).Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))))
        ((mapBundle 𝒜 h).sp ℓ hℓ)),
      (∀ x, 𝒪.ψ x = ψ) ∧ IsScFredholm T ∧ ∀ m, fredholmIndex (T m) = 2 * 𝒪.chern 𝒜 h hc + 2 := by
  classical
  obtain ⟨𝒪, h1, h2, h3⟩ := exists_orbitData_cyl (h0 := h0) (hmono := hmono) (hlt := hlt) hP hγ ha ψ hψ
  have hne : (sp () inftyS : (spheres Unit).S) ≠ sp () zeroS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2.symm
  let q : S2 := zetaS.symm 1
  have hq : zetaS q = 1 := zetaS_symm_apply 1
  have q0 : q ≠ zeroS := fun h => by rw [h, zetaS_zeroS] at hq; exact zero_ne_one hq
  have q1 : q ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (by rw [zetaS_target]; exact mem_univ _))
  have hd : Disjoint (Wc).Γ {(sp () q : (spheres Unit).S)} := Set.disjoint_singleton_right.2 fun h => by
    rcases h with h | h
    exacts [q0 (sp_inj.1 h).2, q1 (sp_inj.1 h).2]
  have hΓ : (Wc).Γ.Nonempty := ⟨_, Or.inl rfl⟩
  have hcard : (Wc).Γ.ncard = 2 := Set.ncard_pair hne.symm
  obtain ⟨d, ⟨𝒱⟩⟩ := exists_domainVar ((Wc).finite.union (finite_singleton (sp () q : (spheres Unit).S)))
  obtain ⟨D⟩ := nonempty_punctChoice h
  obtain ⟨T, -, h5, h6⟩ := 𝒪.index_formula 𝒜 h rfl hΓ (finite_singleton _) hd (by rw [hcard, ncard_singleton]; omega) D 𝒱 hℓ
  refine ⟨𝒪, fun z => hΓ.imp fun x hx => ⟨hx, isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ z)⟩, d, T, h2, h5, fun m => (h6 m).2.trans ?_⟩
  have hmu : ∀ x y, 𝒪.mu x = 𝒪.mu y := fun x y => by
    have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (ψ₁ ψ₂ : SpecialCoord J (stdCS (n - 1))) (e : P₁ = P₂) (e' : ψ₁ = ψ₂) (a1 : IsReebOrbit H P₁) (a2 : IsReebOrbit H P₂) (b1 : ψ₁.IsFor P₁) (b2 : ψ₂.IsFor P₂)
        (c1 : P₁.IsNondegenerate H) (c2 : P₂.IsNondegenerate H), orbitIndex a1 b1 c1 = orbitIndex a2 b2 c2 := by
      rintro P₁ _ ψ₁ _ rfl rfl _ _ _ _ _ _; rfl
    exact key _ _ _ _ ((h1 x).trans (h1 y).symm) ((h2 x).trans (h2 y).symm) _ _ _ _ _ _
  let x₀ : (Wc).Γ := ⟨sp () zeroS, Or.inl rfl⟩
  let x₁ : (Wc).Γ := ⟨sp () inftyS, Or.inr rfl⟩
  have hp : 𝒪.pos = {x₀} := by
    ext x
    rw [OrbitData.pos, Finset.mem_filter, Finset.mem_singleton, h3]
    constructor
    · rintro ⟨-, h⟩
      by_contra hx
      rw [if_neg fun h' => hx (Subtype.ext h')] at h
      norm_num at h
    · rintro rfl; exact ⟨Finset.mem_univ _, if_pos rfl⟩
  have hn : 𝒪.neg = {x₁} := by
    ext x
    rw [OrbitData.neg, Finset.mem_filter, Finset.mem_singleton, h3]
    constructor
    · rintro ⟨-, h⟩
      rcases x.2 with hx | hx
      · rw [if_pos hx] at h; norm_num at h
      · exact Subtype.ext hx
    · rintro rfl; exact ⟨Finset.mem_univ _, if_neg hne⟩
  rw [hp, hn, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton, hmu x₀ x₁, genus_sphere, ncard_singleton]
  push_cast; ring

end Cylinder

end SFT
