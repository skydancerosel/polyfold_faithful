import SFT.Invariance.FrameDegPath
import SFT.MarkedInvariance.UnionFrameSign

/-!
# The sign of a frame of the kernel along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.4.

The operators `T_q` are the linearizations of `f + S_q` along a path `γ(q)`, and `π_q` are linear maps on the tangent vectors at `γ(q)` with values in a space `K` of finite dimension; `π_q(v)` is continuous in `q` for each vector `v` of the chart.

* `good_iff_ker`: `π_q` stabilizes `T_q` without columns if and only if `T_q` is onto and `π_q` maps `ker T_q` isomorphically onto `K`.
* **`eventually_frameSign_eq`**: if this holds for `q = 0`, then it holds for small `q`; and frames of `ker T_0` and `ker T_q` with the same values of `π` have the same sign, for orientations which are transported along the path. The dimension of the kernel is arbitrary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.General

noncomputable section

universe u

namespace SFT

open SFT.Orientation Polyfold.SBLocalization Linearization15 StrongBundle StrongRetr EpGroupoid

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

section Good

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f)
  {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hr : SBLocalization.Reads p L S)
  {Λ : p.c.φ.model.E 0 →L[ℝ] K} {𝒮 : Stab ↥p.T ↥p.K (Fin 0 → ℝ) K} (hπ : ∀ v : ↥p.T, 𝒮.π v = Λ v)

include hr hπ in
/-- **Linear conditions stabilize `L` without columns** if and only if `L` is onto and they map `ker L` isomorphically. -/
theorem good_iff_ker : 𝒮.Good (ptOpr hf p hS) ↔ Surjective L ∧ finrank ℝ (LinearMap.ker L) = finrank ℝ K ∧ ∀ α, L α = 0 → Λ (chartVec p.c.isChart α.1) = 0 → α = 0 := by
  obtain ⟨κ, hκ⟩ := hr.exists_kerEquiv
  have hfin : FiniteDimensional ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) := (ptOpr hf p hS).2.finite_ker
  let φ : LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K) →ₗ[ℝ] K := (𝒮.π : ↥p.T →ₗ[ℝ] _) ∘ₗ Submodule.subtype _
  have hφ : ∀ α, φ (κ α) = Λ (chartVec p.c.isChart α.1.1) := fun α => (hπ _).trans (congrArg Λ (hκ α))
  have hinj : (∀ α, L α = 0 → Λ (chartVec p.c.isChart α.1) = 0 → α = 0) ↔ Injective φ := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h v hv
      have h1 := h (κ.symm v).1 (κ.symm v).2 (by rw [← hφ, κ.apply_symm_apply]; exact hv)
      exact (κ.symm_apply_eq.1 (Subtype.ext h1 : κ.symm v = 0)).trans (map_zero κ)
    · intro h α hα hv
      have h1 := h (κ ⟨α, hα⟩) ((hφ _).trans hv)
      exact congrArg Subtype.val (κ.map_eq_zero_iff.1 h1)
  rw [hinj, hr.surjective_iff, κ.finrank_eq, Stab.good_iff]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨fun v hv hv' => ?_, fun w => ?_⟩⟩
  · have i : Injective φ := (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (h1 v.1 v.2 hv)
    have s : Surjective φ := fun w => by obtain ⟨v, hv, hw⟩ := h2 w; exact ⟨⟨v, hv⟩, hw⟩
    exact ⟨(LinearEquiv.ofBijective φ ⟨i, s⟩).finrank_eq, i⟩
  · exact congrArg Subtype.val ((injective_iff_map_eq_zero _).1 h2 ⟨v, hv⟩ hv')
  · obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).1 h2 w
    exact ⟨v.1, v.2, hv⟩

/-- Every orientation is a sign times a given one. -/
theorem exists_eq_sgn {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {T : FredholmOp E' F'} (r r' : Or T) : ∃ j, r = sgn j r' := by
  rcases eq_or_eq_sgn r' r with h | h
  exacts [⟨0, h.trans (sgn_of_even Even.zero _).symm⟩, ⟨1, h⟩]

end Good

section Path

variable {A : SEP.{u}} {f : A.Obj → A.W} [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace A.P (Prod.snd : (Fin n → ℝ) × A.Obj → A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj A.P (Prod.snd : (Fin n → ℝ) × A.Obj → A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × A.Obj) → (Fin n → ℝ) × A.Obj))]

set_option maxHeartbeats 1600000 in
/-- **The sign of a frame of the kernel is constant for small `q`**, for frames with the same values of the linear conditions `π_q`. -/
theorem eventually_frameSign_eq (hX : A.X.PObj.IsTame) (hbump : A.X.PObj.AdmitsBumpFunctions) (hft : A.B.IsScFredholmSectionTame f) (hsec : A.B.HasScPlusSectionsThrough) {c : StrongBundleChart A.X.PObj A.P} {hc : A.B.IsChart c} {y : (Fin 1 → ℝ) → A.X.PObj.Level 1}
    {hy : ∀ q, A.X.PObj.levelVal 1 (y q) ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc (fun q => A.X.PObj.levelVal 1 (y q)) hy) (hs : ∀ q, A.X.PObj.levelVal 1 (y q) ∈ A.X.PObj.smoothSet) (hγ : (rnPolyfold 1).IsScSmoothMap A.X.PObj fun q => A.X.PObj.levelVal 1 (y q))
    {π : (Fin 1 → ℝ) → c.φ.model.E 0 →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v)
    {L₀ : A.X.PObj.tangentFiber (y (par0 : Icc (0 : Fin 1 → ℝ) 1)) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1))}} (hr₀ : SBLocalization.Reads (chartPtOf c hc (hy (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))) L₀ (D.op hs par0).1)
    (h1 : Surjective L₀) (h2 : finrank ℝ (LinearMap.ker L₀) = finrank ℝ K) (h3 : ∀ α, L₀ α = 0 → π (par0 : Icc (0 : Fin 1 → ℝ) 1) (chartVec c.isChart α.1) = 0 → α = 0) :
    ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, ∀ L : A.X.PObj.tangentFiber (y b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (y b)}, SBLocalization.Reads (chartPtOf c hc (hy b) (hs b)) L (D.op hs b).1 →
      Surjective L ∧ finrank ℝ (LinearMap.ker L) = finrank ℝ K ∧ (∀ α, L α = 0 → π b (chartVec c.isChart α.1) = 0 → α = 0) ∧
        ∀ (hγg : (rnPolyfold 1).IsScSmoothMap A.X.PObj fun q => A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ)))) (h₀ : A.X.PObj.levelVal 1 (y (pt1 0 0 • (b : Fin 1 → ℝ))) = A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1))) (h₁ : A.X.PObj.levelVal 1 (y (pt1 1 0 • (b : Fin 1 → ℝ))) = A.X.PObj.levelVal 1 (y b))
          (o : Orx f hft.toIsScFredholmSection (A.X.PObj.levelVal 1 (y (par0 : Icc (0 : Fin 1 → ℝ) 1))) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))) (o' : Orx f hft.toIsScFredholmSection (A.X.PObj.levelVal 1 (y b)) (hs b)),
          (orLocalTransport hX hbump hft hsec).transport (fun q => A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ)))) hγg h₀ h₁ (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs b) o = o' →
            ∀ {m : ℕ} (a₀ : Fin m → A.X.PObj.tangentFiber (y (par0 : Icc (0 : Fin 1 → ℝ) 1))) (a : Fin m → A.X.PObj.tangentFiber (y b)), m = finrank ℝ K → (∀ i, L₀ (a₀ i) = 0) → (∀ i, L (a i) = 0) → LinearIndependent ℝ a₀ →
              (∀ i, π b (chartVec c.isChart (a i).1) = π (par0 : Icc (0 : Fin 1 → ℝ) 1) (chartVec c.isChart (a₀ i).1)) →
              frameSign (linOr hft.toIsScFredholmSection (hs b) o' L) (fun i => (a i).1) = frameSign (linOr hft.toIsScFredholmSection (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) o L₀) fun i => (a₀ i).1 := by
  have hγc : Continuous fun q => A.X.PObj.levelVal 1 (y q) := continuousOn_univ.1 hγ.continuousOn
  let j : Fin 0 → Fin D.k := Fin.elim0
  have hS : ∀ b : Icc (0 : Fin 1 → ℝ) 1, (D.op hs b).1 ∈ (chartPtOf c hc (hy b) (hs b)).linSet f := fun b => IsStabKernels.mem_linSet D.isStab hft.toIsScFredholmSection (fun q => hs q) b
  have hg : (D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0).Good (D.op hs par0) := (good_iff_ker hft.toIsScFredholmSection (hS par0) hr₀ (Λ := π (par0 : Icc (0 : Fin 1 → ℝ) 1)) (𝒮 := D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0) fun _ => rfl).2 ⟨h1, h2, h3⟩
  have hs₀ := (Stab.good_iff.1 hg).1
  filter_upwards [D.eventually_sameRead_strong hX hbump hft hsec hs hγc j (injective_of_subsingleton _) (fun w => by obtain ⟨v, hv⟩ := hs₀ w; exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero, hv]⟩) hπ hg] with b ⟨hb, hread⟩ L hr
  have hsb := (Stab.good_iff.1 hb).1
  obtain ⟨k1, k2, k3⟩ := (good_iff_ker hft.toIsScFredholmSection (hS b) hr (Λ := π b) (𝒮 := D.stabSub hs j (π b) b) fun _ => rfl).1 hb
  refine ⟨k1, k2, k3, ?_⟩
  rintro hγg h₀ h₁ o _ rfl m a₀ a hm z₀ z ia₀ e
  -- the frames in the charts
  let v₀ : Fin m → Ker (ptOpr hft.toIsScFredholmSection _ (hS par0)) := fun i => ⟨⟨chartVec c.isChart (a₀ i).1, chartVec_mem_T (chartPtOf c hc (hy (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs (par0 : Icc (0 : Fin 1 → ℝ) 1))) (congrArg _ (a₀ i).2)⟩, SFT.Reads.apply_eq_zero hr₀ (z₀ i) rfl⟩
  let v : Fin m → Ker (ptOpr hft.toIsScFredholmSection _ (hS b)) := fun i => ⟨⟨chartVec c.isChart (a i).1, chartVec_mem_T (chartPtOf c hc (hy b) (hs b)) (congrArg _ (a i).2)⟩, SFT.Reads.apply_eq_zero hr (z i) rfl⟩
  have i₀ : LinearIndependent ℝ v₀ := linearIndependent_chart ia₀ fun _ => rfl
  have ia : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff] at ia₀ ⊢
    intro g hsum
    refine ia₀ g (h3 _ (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_smul, z₀, smul_zero]) ?_)
    have h5 := congrArg (fun α => π b (fiberCoord c.isChart (hy b) α)) hsum
    change π (par0 : Icc (0 : Fin 1 → ℝ) 1) (fiberCoord c.isChart (hy (par0 : Icc (0 : Fin 1 → ℝ) 1)) _) = 0
    simp only [map_sum, map_smul, map_zero] at h5 ⊢
    exact (Finset.sum_congr rfl fun i _ => congrArg (g i • ·) (e i).symm).trans h5
  have i₁ : LinearIndependent ℝ v := linearIndependent_chart ia fun _ => rfl
  have n₀ : m = finrank ℝ (Ker (ptOpr hft.toIsScFredholmSection _ (hS par0))) := (hm.trans h2.symm).trans (finrank_ker_reads hft.toIsScFredholmSection (hS par0) hr₀)
  have n₁ : m = finrank ℝ (Ker (ptOpr hft.toIsScFredholmSection _ (hS b))) := (hm.trans k2.symm).trans (finrank_ker_reads hft.toIsScFredholmSection (hS b) hr)
  obtain ⟨i, e2⟩ := exists_eq_sgn (readOr hft.toIsScFredholmSection (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) o (hS par0)) (kerOr (T := ptOpr hft.toIsScFredholmSection _ (hS par0)) hs₀ i₀ n₀)
  obtain ⟨i', e2'⟩ := exists_eq_sgn (readOr hft.toIsScFredholmSection (hs b) ((orLocalTransport hX hbump hft hsec).transport (fun q => A.X.PObj.levelVal 1 (y (q 0 • (b : Fin 1 → ℝ)))) hγg h₀ h₁ (hs (par0 : Icc (0 : Fin 1 → ℝ) 1)) (hs b) o) (hS b)) (kerOr (T := ptOpr hft.toIsScFredholmSection _ (hS b)) hsb i₁ n₁)
  have k := hread hγg h₀ h₁ o
  have k' : Stab.read hb (sgn i' (kerOr hsb i₁ n₁)) = Stab.read hg (sgn i (kerOr hs₀ i₀ n₀)) := (congrArg (Stab.read hb) e2'.symm).trans (k.trans (congrArg (Stab.read hg) e2))
  have hev := Stab.even_iff_of_read_eq hb hg hsb hs₀ i₁ n₁ i₀ n₀ (fun l => (e l).symm) k'
  rw [frameSign_linOr hft.toIsScFredholmSection (hs b) _ (hS b) hr hsb i₁ n₁ e2' (fun i => congrArg _ (a i).2) fun _ => rfl, frameSign_linOr hft.toIsScFredholmSection (hs _) o (hS par0) hr₀ hs₀ i₀ n₀ e2 (fun i => congrArg _ (a₀ i).2) fun _ => rfl]
  by_cases h : Even i
  · rw [h.neg_one_pow, (hev.2 h).neg_one_pow]
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, (Nat.not_even_iff_odd.1 (mt hev.1 h)).neg_one_pow]

end Path

end SFT
