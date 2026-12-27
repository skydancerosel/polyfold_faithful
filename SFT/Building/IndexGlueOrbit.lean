import SFT.Building.IndexGlueChern
import SFT.Building.IndexOrbitClosed

/-!
# The frames over periodic orbits, and their rotation

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 (special coordinates, Definition 18.12) and Lecture 8; preparation for the first Chern number of a glued building.

* `oG`, `oL`: the frame of `ℝ × T Q` over the embedded loop of a periodic orbit, given by special coordinates, and its inverse, as functions of the angle; `loopFrame_orb`: they are a frame over every
  covering of the loop.
* `CylEndAt.exists_asymForm_eq`, `OrbitData.exists_asymForm_eq`: the asymptotic form of the linearized operator with exactly this frame.
* **`OrbitData.exists_frameL`**: frames at the punctures and at the additional points together with their limits.
* **`wind_rot`**: the winding number of the comparison of the frame over the loop with another frame does not change under a small rotation of the loop.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap IsSymm IsLoopSmooth SumV sumCS SmLoop sumSmLoop)
open SFT.EndSystem.EndBundle SFT.Global SFT.Glue
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-! ## 1. The frame as a function of the angle -/

section Orbit

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₁ : ComplexStr F} {P : PeriodicOrbit E Q} (ψ : SpecialCoord J J₁)

variable (P) in
/-- **The frame over the embedded loop**, at the angle `r`. -/
def oG (r : ℝ) : SumV F →L[ℝ] ℝ × (ι → ℝ) := SFT.Fredholm.orbG 𝒜 ψ P r 0

variable (P) in
/-- Its inverse, extended by the projection. -/
def oL (r : ℝ) : ℝ × (ι → ℝ) →L[ℝ] SumV F := (SFT.Fredholm.AsymMap.linv (oG 𝒜 P ψ r)).comp (𝒜.aP (Φ (ψ.loop (r : S¹))))

variable {ψ} (hP : IsReebOrbit H P) (hψ : ψ.IsFor P)
include hP hψ

lemma orbG_eq_oG (θ t : ℝ) : SFT.Fredholm.orbG 𝒜 ψ P θ t = oG 𝒜 P ψ (P.k * t + θ) := ContinuousLinearMap.ext fun z => by
  rw [oG, SFT.Fredholm.orbG_apply 𝒜 hP hψ, SFT.Fredholm.orbG_apply 𝒜 hP hψ, show (P.k * 0 + (P.k * t + θ) : ℝ) = P.k * t + θ by ring]

omit hP hψ in
lemma oG_injective (r : ℝ) : Injective (oG 𝒜 P ψ r) := SFT.Fredholm.OrbitChart.injective_frameT _ r 0

omit hP hψ in
lemma contDiff_oG : ContDiff ℝ ∞ (oG 𝒜 P ψ) := by
  have h : ContDiff ℝ ∞ fun r : ℝ => ((𝒜.emb.orbitChart ψ.loop).frame P.minPeriod (P.k * 0 + r)).comp (SFT.Fredholm.twMap (UnitaryLoop.one J₁) 0) :=
    (((𝒜.emb.orbitChart ψ.loop).contDiff_frame P.minPeriod).comp (contDiff_const.add contDiff_id)).clm_comp contDiff_const
  exact h

omit hP hψ in
lemma contDiff_oL : ContDiff ℝ ∞ (oL 𝒜 P ψ) := by
  obtain ⟨U, -, h1, h2, -⟩ := SFT.Fredholm.AsymMap.linv_spec (F := F) (ι := ι)
  exact (contDiffOn_univ.1 (h2.comp (contDiff_oG (P := P) (ψ := ψ) 𝒜).contDiffOn fun t _ => h1 _ (oG_injective 𝒜 t))).clm_comp (𝒜.contDiff_aP.comp (𝒜.contDiff_loop ψ))

omit hP hψ in
lemma loop_add_int (r : ℝ) (m : ℤ) : ψ.loop ((r + m : ℝ) : S¹) = ψ.loop (r : S¹) := by
  congr 1
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

lemma oG_add_nat (r : ℝ) (k : ℕ) : oG 𝒜 P ψ (r + k) = oG 𝒜 P ψ r := ContinuousLinearMap.ext fun z => by
  have h1 : ψ.loop ((P.k * 0 + r + k : ℝ) : S¹) = ψ.loop ((P.k * 0 + r : ℝ) : S¹) := by exact_mod_cast loop_add_int (ψ := ψ) (P.k * 0 + r) k
  rw [oG, oG, SFT.Fredholm.orbG_apply 𝒜 hP hψ, SFT.Fredholm.orbG_apply 𝒜 hP hψ, show (P.k * 0 + (r + k) : ℝ) = P.k * 0 + r + k by ring, h1, ψ.D_add_nat]

lemma oG_add_int (r : ℝ) (m : ℤ) : oG 𝒜 P ψ (r + m) = oG 𝒜 P ψ r := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact_mod_cast oG_add_nat 𝒜 hP hψ r k
  · rw [← oG_add_nat 𝒜 hP hψ (r + _) k]; congr 1; push_cast; ring

lemma oL_add_int (r : ℝ) (m : ℤ) : oL 𝒜 P ψ (r + m) = oL 𝒜 P ψ r := by rw [oL, oL, oG_add_int 𝒜 hP hψ, loop_add_int]

lemma aP_oG (r : ℝ) (v : SumV F) : 𝒜.aP (Φ (ψ.loop (r : S¹))) (oG 𝒜 P ψ r v) = oG 𝒜 P ψ r v := by
  have h := SFT.Fredholm.AsymMap.proj_frameT 𝒜 hP hψ r (UnitaryLoop.one J₁) 0 v
  rw [show (P.k * 0 + r : ℝ) = r by ring] at h
  exact h

lemma oL_oG (r : ℝ) (v : SumV F) : oL 𝒜 P ψ r (oG 𝒜 P ψ r v) = v := by
  rw [oL, ContinuousLinearMap.comp_apply, aP_oG 𝒜 hP hψ]
  exact SFT.Fredholm.AsymMap.linv_apply (oG_injective 𝒜 r) v

lemma oG_oL (r : ℝ) (w : ℝ × (ι → ℝ)) : oG 𝒜 P ψ r (oL 𝒜 P ψ r w) = 𝒜.aP (Φ (ψ.loop (r : S¹))) w := by
  obtain ⟨z, hz⟩ := SFT.Fredholm.exists_orbG 𝒜 hP hψ r 0 w
  rw [show (P.k * 0 + r : ℝ) = r by ring] at hz
  have hz' : oG 𝒜 P ψ r z = 𝒜.aP (Φ (ψ.loop (r : S¹))) w := hz
  exact (congrArg (oG 𝒜 P ψ r) ((congrArg (SFT.Fredholm.AsymMap.linv (oG 𝒜 P ψ r)) hz'.symm).trans (SFT.Fredholm.AsymMap.linv_apply (oG_injective 𝒜 r) z))).trans hz'

lemma A_oG (r : ℝ) (v : SumV F) : 𝒜.A (Φ (ψ.loop (r : S¹))) (oG 𝒜 P ψ r v) = oG 𝒜 P ψ r ((sumCS J₁).J v) := by
  have h := SFT.Fredholm.orbG_J 𝒜 hP hψ r 0 v
  rw [show (P.k * 0 + r : ℝ) = r by ring] at h
  exact h

lemma oK_eq (r : ℝ) : 𝒜.aK (Φ (ψ.loop (r : S¹))) = oG 𝒜 P ψ r ∘L ((sumCS J₁).J ∘L oL 𝒜 P ψ r) := ContinuousLinearMap.ext fun w => by
  change 𝒜.A _ (𝒜.aP _ w) = _
  rw [← oG_oL 𝒜 hP hψ, A_oG 𝒜 hP hψ]; rfl

lemma isLf_oL {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] {e : SumV F ≃L[ℝ] F₀} (he : ∀ v, e ((sumCS J₁).J v) = Complex.I • e v) (r : ℝ) :
    IsLf ((e : SumV F →L[ℝ] F₀) ∘L oL 𝒜 P ψ r) (𝒜.aK (Φ (ψ.loop (r : S¹)))) where
  cube v := by
    rw [oK_eq 𝒜 hP hψ]
    change oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r (oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r (oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r v)))))))) = -oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r v))
    rw [oL_oG 𝒜 hP hψ, oL_oG 𝒜 hP hψ, (sumCS J₁).sq, map_neg]
  cplx v := by
    rw [oK_eq 𝒜 hP hψ]
    change e (oL 𝒜 P ψ r (oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r v)))) = Complex.I • e (oL 𝒜 P ψ r v)
    rw [oL_oG 𝒜 hP hψ, he]
  inj v h1 h2 := by
    have h3 : oL 𝒜 P ψ r v = 0 := e.injective (h2.trans (map_zero e).symm)
    rw [oK_eq 𝒜 hP hψ] at h1
    change oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r (oG 𝒜 P ψ r ((sumCS J₁).J (oL 𝒜 P ψ r v))))) = -v at h1
    rw [h3, map_zero, map_zero, map_zero, map_zero, map_zero, eq_comm, neg_eq_zero] at h1
    exact h1

/-- **It is a frame over the covering `t ↦ γ(k t)`.** -/
theorem loopFrame_orb : LoopFrame 𝒜 (sumCS J₁) (SFT.Fredholm.sumS (SFT.Fredholm.twOrbit hP hψ 0 (UnitaryLoop.isSmooth_one (J₀ := J₁))).1)
      (fun t => Φ (ψ.loop ((P.k * t : ℝ) : S¹))) (fun t => oG 𝒜 P ψ (P.k * t)) fun t => oL 𝒜 P ψ (P.k * t) := by
  have hk : ContDiff ℝ ∞ fun t : ℝ => (P.k * t : ℝ) := contDiff_const.mul contDiff_id
  have e1 : ∀ t : ℝ, (P.k * (t + 1) : ℝ) = P.k * t + (P.k : ℤ) := fun t => by push_cast; ring
  have eg : (fun t => oG 𝒜 P ψ (P.k * t)) = SFT.Fredholm.orbG 𝒜 ψ P 0 := funext fun t => by rw [orbG_eq_oG 𝒜 hP hψ, add_zero]
  refine ⟨(contDiff_oG 𝒜).comp hk, (contDiff_oL 𝒜).comp hk, fun t => by rw [e1, oG_add_int 𝒜 hP hψ], fun t => by rw [e1, oL_add_int 𝒜 hP hψ], fun t v => oL_oG 𝒜 hP hψ _ v,
    fun t w => oG_oL 𝒜 hP hψ _ w, fun t v => A_oG 𝒜 hP hψ _ v, fun t v => ?_⟩
  have h := SFT.Fredholm.AsymMap.end_eq 𝒜 hP hψ 0 (UnitaryLoop.isSmooth_one (J₀ := J₁)) t v
  rw [eg]
  simp only [add_zero] at h
  have e2 : oL 𝒜 P ψ (P.k * t) = (SFT.Fredholm.AsymMap.linv (SFT.Fredholm.orbG 𝒜 ψ P 0 t)).comp (𝒜.aP (Φ (ψ.loop ((P.k * t : ℝ) : S¹)))) := by rw [oL, ← congrFun eg t]
  have e3 : oG 𝒜 P ψ (P.k * t) = SFT.Fredholm.orbG 𝒜 ψ P 0 t := congrFun eg t
  rw [e2, e3]
  exact h

end Orbit

/-! ## 2. The asymptotic forms with these frames -/

/-- **The asymptotic form at a cylindrical end**, with the frame. -/
theorem CylEndAt.exists_asymForm_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
    (h : W.IsSmoothCylMap J.Jtilde a u) (h1 : CylEndAt W J.Jtilde a u x φ A c q) (S : SmLoop V)
    (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), μ ∉ Ioo (-W.w m x) 0) {G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)} {L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V}
    (F : LoopFrame 𝒜 J₀ S.1 (fun t => Φ (q t)) G L) : ∃ Ψ : (mapBundle 𝒜 h).AsymForm V (mapTerm 𝒜 a u) x, Ψ.J₀ = J₀ ∧ Ψ.S = S.1 ∧ Ψ.φ = φ ∧ Ψ.G = G ∧ Ψ.L = L := by
  have hu := (h.eventually x).2
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hl).2
  have ha := h1.lim_term 𝒜 (h.eventually x).1 hu
  have hP := (h1.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ (q t)) hl h1.per_loop 𝒜.contDiff_aP
  have hK := (h1.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ (q t)) hl h1.per_loop 𝒜.contDiff_aK
  have eP : ∀ t, 𝒜.aP (Φ (q t)) = G t ∘L L t := fun t => ContinuousLinearMap.ext fun w => (F.proj t w).symm
  have eK : ∀ t, 𝒜.aK (Φ (q t)) = G t ∘L (J₀.J ∘L L t) := fun t => ContinuousLinearMap.ext fun w => by
    rw [Ambient.aK, ContinuousLinearMap.comp_apply, eP]; exact F.complex t _
  exact ⟨{
    φ := φ
    hφ := h1.hol
    J₀ := J₀
    S := S.1
    symm := S.2.1
    smooth_S := S.2.2
    gap := gap
    G := G
    L := L
    a := fun t => 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t))
    smooth_G := F.smooth_G
    smooth_L := F.smooth_L
    smooth_a := 𝒜.contDiff_zB.comp (f := fun t => (Φ (q t), (((A, 0) : ℝ × (ι → ℝ)), ((0 : ℝ), deriv (fun t => Φ (q t)) t))))
      (hl.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hl')))
    per_G := F.per_G
    per_L := F.per_L
    per_a := fun t => by
      have e1 := h1.per_loop (Φ := Φ) t
      have e2 := h1.per_deriv (Φ := Φ) t
      rw [e1, e2]
    inv := F.inv
    lim_P := fun k m => (hP.cls k m).congr (s₁ := 0) fun p _ => by rw [mapBundle_P, eP]
    lim_K := fun k m => (hK.cls k m).congr (s₁ := 0) fun p _ => by rw [mapBundle_K, eK]
    lim_A := ha.cls
    eq_S := fun t v => F.eq_zB h1 t v }, rfl, rfl, rfl, rfl, rfl⟩

namespace OrbitData

variable (𝒪 : OrbitData W J a u)

/-- `ε_x k_x`. -/
def sk (x : W.Γ) : ℝ := 𝒪.ε x * (𝒪.P x).k

/-- **The asymptotic form at a puncture**, with the frame `t ↦ oG(ε k t)`. -/
theorem exists_asymForm_eq (h : W.IsSmoothCylMap J.Jtilde a u) (x : W.Γ) :
    ∃ Ψ : (mapBundle 𝒜 h).AsymForm (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u) x.1, Ψ.J₀ = sumCS (stdCS (n - 1)) ∧ Ψ.S = (𝒪.loop x).1 ∧ Ψ.φ = 𝒪.φ x ∧
      Ψ.G = (fun t => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t)) ∧ Ψ.L = fun t => oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := by
  have h1 := 𝒪.end_ x
  have hF := 𝒪.isFor x
  have hψ := 𝒪.hψ x
  have hgap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb x)).1), |μ| ≤ W.w m x.1 → μ = 0 := fun m =>
    SFT.Fredholm.spec_sum (W.lt m x.1) (spec_orbS h1.reeb hF (h1.adm m))
  have F := loopFrame_orb 𝒜 h1.reeb hF
  have h2 := h1.end_
  rcases h1.sign with he | he
  · have hl : 𝒪.loop x = sumSmLoop (𝒪.orb x) := if_pos he
    have e0 : 𝒪.sk x = (𝒪.P x).k := by rw [sk, he, one_mul]
    have e : (fun t : ℝ => Φ ((𝒪.ψ x).loop (((𝒪.P x).k * t : ℝ) : S¹))) = fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹)) := funext fun t => by rw [hψ, he, one_mul]
    rw [e] at F
    rw [hl, e0]
    exact h2.exists_asymForm_eq 𝒜 h (sumSmLoop (𝒪.orb x)) (fun m μ hμ hm => hm.2.ne (hgap m μ hμ (by rw [abs_of_neg hm.2]; linarith [hm.1]))) F
  · have hl : 𝒪.loop x = (sumSmLoop (𝒪.orb x)).neg := if_neg (by rw [he]; norm_num)
    have F' := F.neg
    have e0 : ∀ t : ℝ, 𝒪.sk x * t = (𝒪.P x).k * -t := fun t => by rw [sk, he]; ring
    have e : (fun t : ℝ => Φ ((𝒪.ψ x).loop (((𝒪.P x).k * (-t) : ℝ) : S¹))) = fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹)) := funext fun t => by
      rw [hψ, he, show ((𝒪.P x).k * -t : ℝ) = -1 * (𝒪.P x).k * t by ring]
    rw [e] at F'
    rw [hl]
    simp only [e0]
    refine h2.exists_asymForm_eq 𝒜 h (sumSmLoop (𝒪.orb x)).neg (fun m μ hμ hm => ?_) F'
    exact hm.2.ne (neg_eq_zero.1 (hgap m (-μ) (neg_mem_spec hμ) (by rw [abs_neg, abs_of_neg hm.2]; linarith [hm.1])))

end OrbitData

/-! ## 3. The rotation -/

section Rot

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₁ : ComplexStr F} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J J₁}
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-- **A small rotation of the loop does not change the winding number of the comparison.** -/
theorem wind_rot (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) {K' : ℝ → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)} {G' : ℝ → F₀ →L[ℝ] ℝ × (ι → ℝ)} (hK : Continuous K') (hG : Continuous G') (pK : ∀ t, K' (t + 1) = K' t)
    (pG : ∀ t, G' (t + 1) = G' t) (hR : ∀ t, IsRf (K' t) (G' t)) {e e' : SumV F ≃L[ℝ] F₀} (he : ∀ v, e ((sumCS J₁).J v) = Complex.I • e v) (he' : ∀ v, e' ((sumCS J₁).J v) = Complex.I • e' v)
    (σ : ℤ) {η : ℝ} (hn : ∀ τ : ℝ, |τ| < η → ∀ t : ℝ, NearK (𝒜.aK (Φ (ψ.loop ((σ * t + τ : ℝ) : S¹)))) (K' t)) {τ₀ τ₁ : ℝ} (m₀ m₁ : ℤ) (h0 : |τ₀ - m₀| < η) (h1 : |τ₁ - m₁| < η) {k : ℤ}
    (hw : Wind (fun t : ℝ => cdet (cmp ((e : SumV F →L[ℝ] F₀) ∘L oL 𝒜 P ψ (σ * t + τ₀)) (𝒜.aK (Φ (ψ.loop ((σ * t + τ₀ : ℝ) : S¹)))) (K' t) (G' t))) k) :
    Wind (fun t : ℝ => cdet (cmp ((e' : SumV F →L[ℝ] F₀) ∘L oL 𝒜 P ψ (σ * t + τ₁)) (𝒜.aK (Φ (ψ.loop ((σ * t + τ₁ : ℝ) : S¹)))) (K' t) (G' t))) k := by
  let R : ℝ × ℝ → F₀ →L[ℝ] F₀ := fun p => cmp ((e : SumV F →L[ℝ] F₀) ∘L oL 𝒜 P ψ (σ * p.2 + p.1)) (𝒜.aK (Φ (ψ.loop ((σ * p.2 + p.1 : ℝ) : S¹)))) (K' p.2) (G' p.2)
  have e1 : ∀ (τ t : ℝ) (m : ℤ), R (τ - m, t) = R (τ, t) := fun τ t m => by
    have e2 : (σ * t + (τ - m) : ℝ) = σ * t + τ + (-m : ℤ) := by push_cast; ring
    change cmp (_ ∘L oL 𝒜 P ψ (σ * t + (τ - m))) (𝒜.aK (Φ (ψ.loop ((σ * t + (τ - m) : ℝ) : S¹)))) _ _ = _
    rw [e2, oL_add_int 𝒜 hP hψ, loop_add_int]
  have hr : Continuous fun p : ℝ × ℝ => (σ * p.2 + p.1 : ℝ) := by fun_prop
  have hc : Continuous fun p => cdet (R p) := contDiff_cmp.continuous.comp (((continuous_const.clm_comp ((contDiff_oL (P := P) (ψ := ψ) 𝒜).continuous.comp hr)).prodMk
    (((𝒜.contDiff_aK.comp (𝒜.contDiff_loop ψ)).continuous.comp hr).prodMk ((hK.comp continuous_snd).prodMk (hG.comp continuous_snd)))))
  have hw' : Wind (fun t => cdet (R (τ₀ - m₀, t))) k := hw.congr fun t => by rw [e1]
  have h2 := Wind.homotopyOn (S := {τ : ℝ | |τ| < η}) (H := fun p => cdet (R p)) (by
      rw [show {τ : ℝ | |τ| < η} = Ioo (-η) η from Set.ext fun τ => by simp [abs_lt]]; exact isPreconnected_Ioo) hc.continuousOn
    (fun τ hτ t => cdet_cmp_ne_zero (isLf_oL 𝒜 hP hψ he _) (hR t) (hn τ hτ t)) (fun τ _ t => by
      have e2 : (σ * (t + 1) + τ : ℝ) = σ * t + τ + σ := by ring
      change cdet (cmp (_ ∘L oL 𝒜 P ψ (σ * (t + 1) + τ)) (𝒜.aK (Φ (ψ.loop ((σ * (t + 1) + τ : ℝ) : S¹)))) (K' (t + 1)) (G' (t + 1))) = _
      rw [e2, oL_add_int 𝒜 hP hψ, loop_add_int, pK, pG]) h0 h1 hw'
  -- the change of the isomorphism
  let T : F₀ →L[ℝ] F₀ := (e' : SumV F →L[ℝ] F₀) ∘L (e.symm : F₀ →L[ℝ] SumV F)
  have hT : IsCL T := fun v => by
    change e' (e.symm (Complex.I • v)) = Complex.I • e' (e.symm v)
    rw [← he']; congr 1
    exact e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have hT0 : cdet T ≠ 0 := cdet_ne_zero hT (e'.injective.comp e.symm.injective)
  have h3 := (Wind.const hT0).mul h2
  rw [zero_add] at h3
  refine h3.congr fun t => ?_
  rw [e1, ← cdet_comp hT (cmp_isCL (isLf_oL 𝒜 hP hψ he _) (hR t))]
  congr 1
  ext1 v
  change e' (e.symm (e (oL 𝒜 P ψ _ _))) = e' (oL 𝒜 P ψ _ _)
  rw [e.symm_apply_apply]

end Rot

/-! ## 4. The frames with their limits -/

section Lim

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A frame near the puncture with the limits of the asymptotic form. -/
theorem exists_limAt (Ψ : B.AsymForm V A x) (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) :
    ∃ Θ : B.Frame V A, Θ.x = x ∧ Θ.x ∈ Θ.U ∧ Θ.J₀ = Ψ.J₀ ∧ Θ.S = Ψ.S ∧ Θ.φ = Ψ.φ ∧ LimAt Θ (fun t => Ψ.G t ∘L (Ψ.J₀.J ∘L Ψ.L t)) Ψ.G Ψ.L := by
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7⟩ := Ψ.exists_frame_lim hA hx
  exact ⟨Θ, h1, h2, h3, h4, h5, ⟨Ψ.smooth_G.continuous, Ψ.smooth_L.continuous, Ψ.per_G, Ψ.per_L, Ψ.inv, fun t => by rw [h3], by rw [h5]; exact h6, by rw [h5]; exact h7⟩⟩

variable {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts)

/-- At a regular point: the asymptotic form with `S = 0` in a given coordinate, with constant frames. -/
theorem exists_asymForm_const {z : X.S} (hz : z ∉ W.pts) (hA : B.IsZeroOrder A) (J₀ : ComplexStr V) {g : V →L[ℝ] F} {l : F →L[ℝ] V} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z)
    (hKg : ∀ v, B.K z (g v) = g (J₀.J v)) (hgl : ∀ v, g (l v) = B.P z v) (hlg : ∀ v, l (g v) = v) :
    ∃ Ψ : (B.addP hZ hd).AsymForm V A z, Ψ.J₀ = J₀ ∧ Ψ.S = 0 ∧ Ψ.φ = φ ∧ Ψ.G = (fun _ => g) ∧ Ψ.L = fun _ => l := by
  have hP := smNear_coeff B.P_coeff hz
  have hK := smNear_coeff B.K_coeff hz
  exact ⟨{
    φ := φ
    hφ := hφ
    J₀ := J₀
    S := 0
    symm := isSymm_zero
    smooth_S := isLoopSmooth_zero
    gap := fun m μ hμ h => h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m z, show (W.addP hZ hd).w m z = W.w m z from rfl]))
    G := fun _ => g
    L := fun _ => l
    a := fun _ => 0
    smooth_G := contDiff_const
    smooth_L := contDiff_const
    smooth_a := contDiff_const
    per_G := fun _ => rfl
    per_L := fun _ => rfl
    per_a := fun _ => rfl
    inv := fun _ => hlg
    lim_P := fun n m => (hP.end_sub hφ n (W.w_pos m z).le (W.lt m z)).congr (s₁ := 0) fun p _ =>
      congrArg (B.P (X.polar φ p) - ·) (ContinuousLinearMap.ext fun v => (hgl v).symm)
    lim_K := fun n m => (hK.end_sub hφ n (W.w_pos m z).le (W.lt m z)).congr (s₁ := 0) fun p _ =>
      congrArg (B.K (X.polar φ p) - ·) (ContinuousLinearMap.ext fun v => by
        change B.K z v = g (J₀.J (l v)); rw [← hKg, hgl, B.K_P z hz])
    lim_A := fun n m => (end_ds (a := fun y => (A y).flip) hφ (fun c => smNear_term hA hz hφ c) n (W.w_pos m z).le (W.lt m z)).congr (s₁ := 0) fun p _ => (sub_zero _).symm
    eq_S := fun t v => by simp }, rfl, rfl, rfl, rfl, rfl⟩

end Lim

namespace OrbitData

variable (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts)

/-- The bundle with the additional points. -/
abbrev bdP : (W.addP hZ hd).EndBundle (ℝ × (ι → ℝ)) := (mapBundle 𝒜 h).addP hZ hd

/-- **A frame at a puncture or an additional point `x`, in the coordinate of `𝒪` or in the given coordinate `φ_x`, with its limits.** -/
structure FrameL (φZ : X.S → OpenPartialHomeomorph X.S ℂ) (x : (W.addP hZ hd).Γ) where
  Θ : (bdP 𝒜 h hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)
  G₀ : ℝ → SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ)
  L₀ : ℝ → ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))
  at_x : Θ.x = x.1
  mem : Θ.x ∈ Θ.U
  J_eq : Θ.J₀ = sumCS (stdCS (n - 1))
  loop_Γ : ∀ hx : x.1 ∈ W.Γ, Θ.loop = 𝒪.loop ⟨x.1, hx⟩
  loop_Z : x.1 ∈ Z → Θ.loop = Mdl.zeroLoop _
  lim : LimAt Θ (fun t => G₀ t ∘L ((sumCS (stdCS (n - 1))).J ∘L L₀ t)) G₀ L₀
  spec_Γ : ∀ hx : x.1 ∈ W.Γ, Θ.φ = 𝒪.φ ⟨x.1, hx⟩ ∧ G₀ = (fun t => oG 𝒜 (𝒪.P ⟨x.1, hx⟩) (𝒪.ψ ⟨x.1, hx⟩) (𝒪.sk ⟨x.1, hx⟩ * t)) ∧ L₀ = fun t => oL 𝒜 (𝒪.P ⟨x.1, hx⟩) (𝒪.ψ ⟨x.1, hx⟩) (𝒪.sk ⟨x.1, hx⟩ * t)
  spec_Z : x.1 ∈ Z → Θ.φ = φZ x.1 ∧ (∀ t, G₀ t = G₀ 0) ∧ (∀ t, L₀ t = L₀ 0) ∧ G₀ 0 ∘L ((sumCS (stdCS (n - 1))).J ∘L L₀ 0) = 𝒜.aK (Φ (u x.1))

/-- **These frames exist.** -/
theorem exists_frameL {φZ : X.S → OpenPartialHomeomorph X.S ℂ} (hφZ : ∀ z ∈ Z, X.IsHolChart (φZ z) z) (x : (W.addP hZ hd).Γ) : Nonempty (𝒪.FrameL 𝒜 h hZ hd φZ x) := by
  have hA := isZeroOrder_mapTerm 𝒜 h
  by_cases hx : x.1 ∈ W.Γ
  · obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := 𝒪.exists_asymForm_eq 𝒜 h ⟨x.1, hx⟩
    obtain ⟨Θ, i1, i2, i3, i4, i5, i6⟩ := exists_limAt (Ψ.addP hZ hd) (isZeroOrder_addP hZ hd hA) (Or.inl x.2)
    have hz : x.1 ∉ Z := fun hz => disjoint_left.1 (disjoint_punct hd) hx hz
    exact ⟨⟨Θ, Ψ.G, Ψ.L, i1, i2, i3.trans h1, fun _ => Subtype.ext (i4.trans h2), fun h' => absurd h' hz, by rw [← h1]; exact i6, fun _ => ⟨i5.trans h3, h4, h5⟩, fun h' => absurd h' hz⟩⟩
  · have hz : x.1 ∈ Z := x.2.resolve_left hx
    have hzp := notMem_pts hd hz
    have hV : Global.IsCxMap (CxE n) ((mapBundle 𝒜 h).K x.1) := isCxMap_aK 𝒜 _
    set J₀ := sumCS (stdCS (n - 1))
    obtain ⟨g₀, a1, a2⟩ := Global.exists_fib hV
    obtain ⟨e, he⟩ := Global.exists_cx_equiv (CxE n) (J₀.J : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] _) J₀.sq (by rw [J₀.finrank_eq, cdim_sum 𝒪])
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_asymForm_const hZ hd hzp hA J₀ (hφZ _ hz) (g := g₀ ∘L (e : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n))
      (l := (e.symm : CxE n →L[ℝ] SumV (GWMemoir.StdE (n - 1))) ∘L Global.lInv g₀ ((mapBundle 𝒜 h).K x.1)) (fun v => by
        change (mapBundle 𝒜 h).K x.1 (g₀ (e v)) = g₀ (e (J₀.J v))
        rw [a2, he]) (fun v => by
        change g₀ (e (e.symm _)) = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (Global.lInv_right hV a1 a2 v).trans (by rw [(mapBundle 𝒜 h).K_K _ hzp, neg_neg])) fun v => by
        change e.symm (Global.lInv g₀ ((mapBundle 𝒜 h).K x.1) (g₀ (e v))) = v
        exact (congrArg e.symm (Global.lInv_left a1 a2 (e v))).trans (e.symm_apply_apply v)
    obtain ⟨Θ, i1, i2, i3, i4, i5, i6⟩ := exists_limAt Ψ (isZeroOrder_addP hZ hd hA) (Or.inl x.2)
    rw [h1] at i6
    refine ⟨⟨Θ, Ψ.G, Ψ.L, i1, i2, i3.trans h1, fun h' => absurd h' hx, fun _ => Subtype.ext (i4.trans h2), i6, fun h' => absurd h' hx, fun _ =>
      ⟨i5.trans h3, fun t => by rw [h4], fun t => by rw [h5], ContinuousLinearMap.ext fun v => ?_⟩⟩⟩
    rw [h4, h5]
    change g₀ (e (J₀.J (e.symm (Global.lInv g₀ ((mapBundle 𝒜 h).K x.1) v)))) = (mapBundle 𝒜 h).K x.1 v
    rw [he, e.apply_symm_apply, ← a2, Global.lInv_right hV a1 a2, (mapBundle 𝒜 h).K_K _ hzp, neg_neg, (mapBundle 𝒜 h).K_P _ hzp]

/-- The frames at the punctures. -/
def framesL {φZ : X.S → OpenPartialHomeomorph X.S ℂ} (T : ∀ x, 𝒪.FrameL 𝒜 h hZ hd φZ x) : (bdP 𝒜 h hZ hd).PunctureFrames (mapTerm 𝒜 a u) where
  V _ := SumV (GWMemoir.StdE (n - 1))
  Φ x := (T x).Θ
  at_x x := (T x).at_x
  mem x := (T x).mem

/-- **The first Chern number can be computed with these frames.** -/
theorem c1_eq_framesL [Nonempty X.S] [Fintype (W.addP hZ hd).Γ] (hc : ∀ z : X.S, ∃ x ∈ (W.addP hZ hd).Γ, z ∈ connectedComponent x) {φZ : X.S → OpenPartialHomeomorph X.S ℂ}
    (T : ∀ x, 𝒪.FrameL 𝒜 h hZ hd φZ x) (𝒢 : GlobalFrame (CxE n) (𝒪.framesL 𝒜 h hZ hd T)) : 𝒪.c1 𝒜 h = 𝒢.chern := by
  let _ : Fintype W.Γ := W.finite.fintype
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : (W.addP hZ hd).Γ, ε < (W.addP hZ hd).w 1 x.1 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : (W.addP hZ hd).Γ, ε < (W.addP hZ hd).w 1 x.1 := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds ((W.addP hZ hd).w_pos 1 x.1))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  rw [𝒪.c1_eq_chernP 𝒜 h hZ hd hc, chernP]
  have h1 := chern_change (isMatched_addP hZ hd (isMatched_mapBundle 𝒜 h)) (isZeroOrder_addP hZ hd (isZeroOrder_mapTerm 𝒜 h))
    ((values_addP hZ hd (values_mapBundle 𝒜 h)).exists_globalFrame (𝒪.framesP 𝒜 h hZ hd) hc).some 𝒢 hε fun x hx => hε' ⟨x, hx⟩
  have h2 : ∀ x, czE ((𝒪.framesP 𝒜 h hZ hd).Φ x).J₀ ((𝒪.framesP 𝒜 h hZ hd).Φ x).loop ε = czE ((𝒪.framesL 𝒜 h hZ hd T).Φ x).J₀ ((𝒪.framesL 𝒜 h hZ hd T).Φ x).loop ε := fun x => by
    obtain ⟨-, -, a1, a2, a3⟩ := (𝒪.exists_frameP 𝒜 h hZ hd x).choose_spec
    have b1 : ((𝒪.framesP 𝒜 h hZ hd).Φ x).J₀ = ((𝒪.framesL 𝒜 h hZ hd T).Φ x).J₀ := a1.trans (T x).J_eq.symm
    have b2 : ((𝒪.framesP 𝒜 h hZ hd).Φ x).loop = ((𝒪.framesL 𝒜 h hZ hd T).Φ x).loop := by
      rcases x.2 with hx | hx
      · exact (a2 hx).trans ((T x).loop_Γ hx).symm
      · exact (a3 hx).trans ((T x).loop_Z hx).symm
    rw [b1, b2]; rfl
  rw [Finset.sum_congr rfl fun x _ => h2 x] at h1
  linarith

end OrbitData

end SFT
