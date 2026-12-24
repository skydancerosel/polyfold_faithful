import GWMemoir.General.SmallDifference

/-!
# Continuity of sections given by smooth readings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, used for the continuity of the maps
`Φ_d` in Lemma 3.32.

Let `c : S → Q` be of class `(3, δ₀)`, `A` a separated atlas along `c`, and `v ↦ f_v` a linear family of functions
of class `(3, δ₀)` on `S`, with values in a vector space `F`.  Let `g_v` be sections along `c` which in every chart
`ψ` of `Q`, over compact sets, are given by `Tψ g_v = Φ(ψ(c), f_v)` with a smooth `Φ`.  Then `v ↦ g_v` is
continuous with values in `H^{3,δ₀}_c(S, c^*TQ)`.

* `HolAtlas.HasSmoothReadings`: the condition on `g`.
* `HolAtlas.exists_disc_family`, `HolAtlas.exists_neck_family`: the blocks.
* **`HolAtlas.tendsto_of_smoothReadings`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {c : X.S → Q}

namespace HolAtlas

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (c) in
/-- **The sections `g_v` are smooth functions of `c` and `f_v`** in the charts of `Q`, over compact sets, for `v` near
`v₀` in `R`. -/
def HasSmoothReadings (f : V →ₗ[ℝ] (X.S → F)) (R : Set V) (v₀ : V) (g : V → Section E X) : Prop :=
  ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, ∀ (k : Fin (finrank ℝ E)) (Y : Set X.S), IsCompact Y →
    (∀ y ∈ Y, c y ∈ ψ.source) → ∃ Φ : E × F → ℝ, ContDiff ℝ ∞ Φ ∧
      ∀ᶠ v in 𝓝[R] v₀, ∀ y ∈ Y, crd k (rd ψ (c y) (g v y)) = Φ (ψ (c y), f v y)

/-- Coordinates of `E × F`. -/
def pairEquiv (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (E × F) ≃L[ℝ] (Fin (finrank ℝ (E × F)) → ℝ) :=
  (Module.finBasis ℝ (E × F)).equivFun.toContinuousLinearEquiv

/-- The coordinate `j` of `E × F`. -/
def pairCoord (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (j : Fin (finrank ℝ (E × F))) :
    (E × F) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ (E × F)) => ℝ) j).comp
    (pairEquiv E F).toContinuousLinearMap

/-- The family `v ↦ (0, f_v)`. -/
def pairLin (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V →ₗ[ℝ] (X.S → F)) :
    V →ₗ[ℝ] (X.S → E × F) where
  toFun v := fun y => (0, f v y)
  map_add' v w := funext fun y => Prod.ext (add_zero _).symm (congrFun (map_add f v w) y)
  map_smul' a v := funext fun y => Prod.ext (smul_zero _).symm (congrFun (map_smul f a v) y)

variable {A : HolAtlas (E := E) X c} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {f : V →ₗ[ℝ] (X.S → F)} {R : Set V} {v₀ : V} {g : V → Section E X}

lemma pair_eq (ψ : OpenPartialHomeomorph Q E) (v : V) :
    (fun y => (ψ (c y), f v y)) = fun y => ((ψ (c y), 0) : E × F) + pairLin E f v y :=
  funext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm

/-- **The disc blocks of `g_v`** are values of a function which is continuous at `v₀`. -/
theorem exists_disc_family (hcl : MapClass (E := E) 3 (δ 0) c) (hf : ∀ y, Continuous fun v => f v y)
    (hfc : ∀ v y, PtClass 3 (δ 0) (f v) y) (hg : HasSmoothReadings c f R v₀ g) (i : A.ι)
    (k : Fin (finrank ℝ E)) :
    ∃ P : V → H 3 (Neck.δ_nonneg δ h0 hmono 0), ContinuousAt P v₀ ∧ ∀ᶠ v in 𝓝[R] v₀,
      ∀ a : H 3 (Neck.δ_nonneg δ h0 hmono 0), (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discRep i k (g v) → a = P v := by
  set ψ := A.discQ i
  have hψ := A.discQ_mem i
  have hd := Neck.δ_nonneg δ h0 hmono 0
  set K := pairEquiv E F
  set Y : Set X.S := (A.disc i).symm '' Metric.closedBall 0 2
  have hYs : Y ⊆ (A.disc i).source := by
    rintro _ ⟨z, hz, rfl⟩; exact (A.disc i).map_target (A.disc_target i hz)
  have hY : IsCompact Y := (isCompact_closedBall _ _).image_of_continuousOn
    ((A.disc i).continuousOn_symm.mono (A.disc_target i))
  obtain ⟨Φ, hΦ, hΦv⟩ := hg ψ hψ k Y hY fun y hy => A.disc_image i y (hYs hy)
  have hread : ∀ {f : X.S → E × F}, (∀ y ∈ (A.disc i).source, PtClass 3 (δ 0) f y) → ∀ j,
      ∃ a : H 3 hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
        cutRead chiP (A.discPt i) 0 (A.discPt i 0) (fun y => K (f y) j) := fun {f} hf j => by
    obtain ⟨a, ha⟩ := exists_disc_good (d := δ 0) i (fun y hy => (hf y hy).off
      fun hyn => Set.disjoint_left.1 (A.disc_avoid i) hy hyn)
      (pairCoord E F j) contDiff_chiP
      (fun p hp => chiP_eq_zero hp) hd
    refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
    simp only [cutRead, smul_eq_mul, zero_mul, sub_zero]; rfl
  obtain ⟨r, hr, hrv⟩ := exists_input (hd := hd) chiP (A.discPt i) 0 (A.discPt i 0) K
    (fun y => ((ψ (c y), 0) : E × F)) (pairLin E f) (fun y => continuous_const.prodMk (hf y))
    (hread fun y hy => (hcl.read le_rfl hψ (A.disc_image i y hy)).pair (PtClass.const h0 (0 : F)))
    fun v => hread fun y _ => (PtClass.const h0 (0 : E)).pair (hfc v y)
  -- the cut-off as an element of `H`
  obtain ⟨q, hq⟩ := exists_disc_good (k := 3) (d := δ 0) (F := ℝ) (f := fun _ : X.S => (1 : ℝ)) i
    (fun y hy => (PtClass.const (k := 3) (y := y) h0 (1 : ℝ)).off
      fun hyn => Set.disjoint_left.1 (A.disc_avoid i) hy hyn)
    (ContinuousLinearMap.id ℝ ℝ) contDiff_discCut
    (fun p hp => discCut_eq_zero fun h => hp (by
      simp only [closedDisc, mem_ofPred_eq] at h; simp only [KP, mem_ofPred_eq]; linarith)) hd
  obtain ⟨P, hP, hPv⟩ := exists_comp_family (hd := hd) le_rfl K hΦ (v₀ := v₀)
    (c := fun _ => (0 : E × F)) continuousAt_const hr
    (R := fun v p => cutRead chiP (A.discPt i) 0 (A.discPt i 0)
      (fun y => ((ψ (c y), 0) : E × F) + pairLin E f v y) p) hrv 0 q
  have hYp : ∀ p, discCut p ≠ 0 → A.discPt i p ∈ Y := fun p hp => by
    have h5 : p ∈ closedDisc := by
      by_contra h; exact hp (discCut_eq_zero h)
    simp only [closedDisc, mem_ofPred_eq] at h5
    exact ⟨stripDisc p, mem_closedBall_zero_iff.2 (norm_stripDisc_le_two (by linarith)), rfl⟩
  refine ⟨fun v => P v + Φ 0 • q, hP.add continuousAt_const, ?_⟩
  filter_upwards [hΦv] with v h2 a ha
  refine H_eq_of_ae (ha.trans ?_)
  filter_upwards [val_add_ae (P v) (Φ 0 • q), val_smul_ae (Φ 0) q, hPv v, hq] with p h1 h2' h3 h4
  rw [h1, h2', h3, h4]
  change discCut p * crd k (rd ψ (c (A.discPt i p)) (g v (A.discPt i p))) = _
  by_cases hp : discCut p = 0
  · simp only [hp]; ring
  · rw [h2 _ (hYp p hp)]
    have h5 : p ∈ closedDisc := by
      by_contra h; exact hp (discCut_eq_zero h)
    have h6 := congrFun (pair_eq (c := c) (f := f) ψ v) (A.discPt i p)
    simp only [cutRead, zero_smul, sub_zero, zero_add, ContinuousLinearMap.id_apply, mul_one,
      smul_eq_mul, chiP_eq_one h5, one_smul, ← h6]
    ring

/-- **The neck blocks of `g_v`** are values of functions which are continuous at `v₀`. -/
theorem exists_neck_family (hA : A.IsSeparated) (hcl : MapClass (E := E) 3 (δ 0) c)
    (hf : ∀ y, Continuous fun v => f v y) (hfc : ∀ v y, PtClass 3 (δ 0) (f v) y)
    (hg : HasSmoothReadings c f R v₀ g) (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    ∃ (C : V → ℝ) (P : V → H 3 (Neck.δ_nonneg δ h0 hmono 0)), ContinuousAt C v₀ ∧ ContinuousAt P v₀ ∧
      ∀ᶠ v in 𝓝[R] v₀, A.neckConst x k (g v) = C v ∧
        ∀ a : H 3 (Neck.δ_nonneg δ h0 hmono 0), (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x k (g v) → a = P v := by
  set ψ := A.neckQ x
  have hψ := A.neckQ_mem x
  have hd := Neck.δ_nonneg δ h0 hmono 0
  set K := pairEquiv E F
  set Y : Set X.S := (A.neck x).symm '' Metric.closedBall 0 1
  have hYs : Y ⊆ (A.neck x).source := by
    rintro _ ⟨z, hz, rfl⟩; exact (A.neck x).map_target (A.neck_target x hz)
  have hY : IsCompact Y := (isCompact_closedBall _ _).image_of_continuousOn
    ((A.neck x).continuousOn_symm.mono (A.neck_target x))
  have hxY : x.1 ∈ Y := ⟨0, Metric.mem_closedBall_self zero_le_one, by
    rw [← A.neck_zero x, (A.neck x).left_inv (A.neck_mem x)]⟩
  have hYp : ∀ p : ℝ × ℝ, 0 ≤ p.1 → A.neckPt x p ∈ Y := fun p hp =>
    ⟨expPolar p, mem_closedBall_zero_iff.2 (by
      rw [norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])), rfl⟩
  obtain ⟨Φ, hΦ, hΦv⟩ := hg ψ hψ k Y hY fun y hy => A.neck_image x y (hYs hy)
  -- the larger cut-off
  obtain ⟨η, hη, hη1, hηt⟩ := A.exists_neck_margin x
  set b : ℝ → ℝ := fun s => Real.smoothTransition ((s + η) / η)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)
  have hb0 : ∀ s ≤ -η, b s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  have hb1 : ∀ s, 0 ≤ s → b s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)
  set χ : ℝ × ℝ → ℝ := fun p => b p.1
  have hread : ∀ {f : X.S → E × F}, (∀ y ∈ (A.neck x).source, PtClass 3 (δ 0) f y) → ∀ j,
      ∃ a : H 3 hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
        cutRead χ (A.neckPt x) 1 x.1 (fun y => K (f y) j) := fun {f} hf j => by
    obtain ⟨a, ha⟩ := exists_neck_good (d := δ 0) hA x hf
      (pairCoord E F j) hb hb0
      (fun s hs => hb1 s (by linarith)) hηt hd
    refine ⟨a, ha.trans (Eventually.of_forall fun p => ?_)⟩
    simp only [cutRead, smul_eq_mul, one_mul]; rfl
  obtain ⟨r, hr, hrv⟩ := exists_input (hd := hd) χ (A.neckPt x) 1 x.1 K
    (fun y => ((ψ (c y), 0) : E × F)) (pairLin E f) (fun y => continuous_const.prodMk (hf y))
    (hread fun y hy => (hcl.read le_rfl hψ (A.neck_image x y hy)).pair (PtClass.const h0 (0 : F)))
    fun v => hread fun y _ => (PtClass.const h0 (0 : E)).pair (hfc v y)
  have hcx : ContinuousAt (fun v => ((ψ (c x.1), f v x.1) : E × F)) v₀ :=
    (continuous_const.prodMk (hf x.1)).continuousAt
  set q : H 3 hd := toH 3 hd isTest_betaCorrection
  obtain ⟨P, hP, hPv⟩ := exists_comp_family (hd := hd) le_rfl K hΦ (v₀ := v₀)
    (c := fun v => ((ψ (c x.1), f v x.1) : E × F)) hcx hr
    (R := fun v p => cutRead χ (A.neckPt x) 1 x.1
      (fun y => ((ψ (c y), 0) : E × F) + pairLin E f v y) p) hrv 1 q
  refine ⟨fun v => Φ (ψ (c x.1), f v x.1), P,
    ContinuousAt.comp (g := Φ) hΦ.continuous.continuousAt hcx, hP, ?_⟩
  filter_upwards [hΦv] with v h2
  have hC : A.neckConst x k (g v) = Φ (ψ (c x.1), f v x.1) := h2 _ hxY
  refine ⟨hC, fun a ha => H_eq_of_ae (ha.trans ?_)⟩
  filter_upwards [hPv v, val_toH (m := 3) (hδ := hd) isTest_betaCorrection] with p h1 h2'
  rw [h1, h2']
  change Real.smoothTransition p.1 * (crd k (rd ψ (c (A.neckPt x p)) (g v (A.neckPt x p))) -
    A.neckConst x k (g v)) = _
  rw [hC]
  have h6 := fun y => congrFun (pair_eq (c := c) (f := f) ψ v) y
  simp only [cutRead, one_smul, ← h6]
  rcases le_or_gt 0 p.1 with hp | hp
  · rw [h2 _ (hYp p hp)]
    simp only [χ, hb1 _ hp, Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 + 2 by linarith),
      one_smul, add_sub_cancel]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos hp.le]
    rcases le_or_gt (-1) p.1 with hp1 | hp1
    · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 + 2 by linarith)]; ring
    · simp only [χ, hb0 _ (show p.1 ≤ -η by linarith), zero_smul, add_zero, sub_self, mul_zero,
        zero_mul]

/-- **The sections `g_v` depend continuously on `v`**, with values in `H^{3,δ₀}_c(S, c^*TQ)`. -/
theorem tendsto_of_smoothReadings (hA : A.IsSeparated) (hcl : MapClass (E := E) 3 (δ 0) c)
    (hf : ∀ y, Continuous fun v => f v y) (hfc : ∀ v y, PtClass 3 (δ 0) (f v) y)
    (hg : HasSmoothReadings c f R v₀ g) (hv₀ : v₀ ∈ R) {t₀ : (A.blocks δ h0 hmono) 0}
    (ht₀ : IsRep (g v₀) t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[R] v₀, ∀ t : (A.blocks δ h0 hmono) 0, IsRep (g v) t → ‖t - t₀‖ < ε := by
  choose P hP hPv using fun (i : A.ι) k =>
    exists_disc_family (A := A) (h0 := h0) (hmono := hmono) hcl hf hfc hg i k
  choose C P' hC hP' hPv' using fun x k =>
    exists_neck_family (h0 := h0) (hmono := hmono) hA hcl hf hfc hg x k
  have h1 := eventually_all.2 fun i => eventually_all.2 fun k => hPv i k
  have h2 := eventually_all.2 fun x => eventually_all.2 fun k => hPv' x k
  have n1 : ∀ᶠ v in 𝓝[R] v₀, ∀ i k, ‖P i k v - P i k v₀‖ < ε :=
    nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_all.2 fun k =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (hP i k).tendsto).eventually (gt_mem_nhds hε))
  have n2 : ∀ᶠ v in 𝓝[R] v₀, ∀ x k, ‖C x k v - C x k v₀‖ < ε :=
    nhdsWithin_le_nhds (eventually_all.2 fun x => eventually_all.2 fun k =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (hC x k).tendsto).eventually (gt_mem_nhds hε))
  have n3 : ∀ᶠ v in 𝓝[R] v₀, ∀ x k, ‖P' x k v - P' x k v₀‖ < ε :=
    nhdsWithin_le_nhds (eventually_all.2 fun x => eventually_all.2 fun k =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (hP' x k).tendsto).eventually (gt_mem_nhds hε))
  have h1₀ := h1.self_of_nhdsWithin hv₀
  have h2₀ := h2.self_of_nhdsWithin hv₀
  filter_upwards [h1, h2, n1, n2, n3] with v k1 k2 k3 k4 k5 t ht
  refine norm_blocks_lt hε (fun i k => ?_) fun x k => ⟨?_, ?_⟩
  · change ‖discBlock t i k - discBlock t₀ i k‖ < ε
    rw [k1 i k _ (ht.1 i k), h1₀ i k _ (ht₀.1 i k)]; exact k3 i k
  · change |(neckBlock t x k).1 - (neckBlock t₀ x k).1| < ε
    rw [(ht.2 x k).1, (ht₀.2 x k).1, (k2 x k).1, (h2₀ x k).1]; exact k4 x k
  · change ‖(neckBlock t x k).2 - (neckBlock t₀ x k).2‖ < ε
    rw [(k2 x k).2 _ (ht.2 x k).2, (h2₀ x k).2 _ (ht₀.2 x k).2]; exact k5 x k

end HolAtlas

end GWMemoir.General
