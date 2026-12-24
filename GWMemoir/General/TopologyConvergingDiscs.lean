import GWMemoir.General.VaryingStructures
import GWMemoir.General.TopologyRetraction

/-!
# Surfaces with converging charts are diffeomorphic to the limit

A tool for the countability of the set of types of noded surfaces (HWZ, *Applications of Polyfold Theory I*, Memoirs
AMS 248, no. 1179, §2.1, Theorem 2.2).

Let `X` be a closed Riemann surface embedded by `f` in a vector space `V`, and `Y_i` closed Riemann surfaces with
maps `f_i : Y_i → V`.  Let the surfaces be covered by finitely many holomorphic discs `h_l`, `h_{i,l}`, such that
`f_i ∘ h_{i,l} → f ∘ h_l` with all derivatives, and let points of `Y_i` with `|f_i(y) - f_i(y')| < λ` lie in one disc.  Then
`Φ_i = π ∘ f_i`, with a smooth retraction `π` onto `f(X)`, is a diffeomorphism `Y_i → X` for almost all `i`, and the complex
structures transported to `X` converge to that of `X`.

* `ConvergingDiscs`: the hypotheses.
* **`ConvergingDiscs.exists_diffeo`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

/-- A condition which holds near every point of a compact set holds on the set for almost all `i`. -/
lemma eventually_forall_mem_of_prod {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {K : Set X}
    (hK : IsCompact K) {P : ι → X → Prop} (h : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  refine hK.induction_on (p := fun K => ∀ᶠ i in l, ∀ x ∈ K, P i x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ h => absurd h (notMem_empty _)
  · exact fun s t hst ht => ht.mono fun i hi x hx => hi x (hst hx)
  · intro s t hs ht
    filter_upwards [hs, ht] with i h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  · intro x hx
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h x hx)
    exact ⟨{x | q x}, mem_nhdsWithin_of_mem_nhds hq, hp.mono fun i hi x hx => hpq hi hx⟩

variable {ι : Type*} {𝓁 : Filter ι} {N : Type} [Finite N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **Surfaces `Y_i` with discs and maps to `V`** which converge to those of `X`. -/
structure ConvergingDiscs (𝓁 : Filter ι) (X : NodalSurface 0) (φ : N → OpenPartialHomeomorph X.S ℂ) (f : X.S → V)
    (Y : ι → NodalSurface 0) (χ : ∀ i, N → OpenPartialHomeomorph (Y i).S ℂ) (F : ∀ i, (Y i).S → V) (c : ℝ) :
    Prop where
  hol : ∀ l, HolChart X.j (φ l)
  target : ∀ l, closedBall 0 1 ⊆ (φ l).target
  cover : ∀ x, ∃ l, ∃ z ∈ ball (0 : ℂ) (1 / 4), (φ l).symm z = x
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f
  injective : Injective f
  immersion : ∀ x, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) f x)
  hol' : ∀ i l, HolChart (Y i).j (χ i l)
  target' : ∀ i l, closedBall 0 1 ⊆ (χ i l).target
  cover' : ∀ i x, ∃ l, ∃ z ∈ ball (0 : ℂ) (1 / 4), (χ i l).symm z = x
  smooth' : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (F i)
  pos : 0 < c
  sep : ∀ i l, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ y, ‖F i ((χ i l).symm z) - F i y‖ < c →
    ∃ w ∈ closedBall (0 : ℂ) (3 / 8), (χ i l).symm w = y
  conv : ∀ l, ∀ z ∈ ball (0 : ℂ) 1,
    PointJetConv ⊤ 𝓁 (fun i w => F i ((χ i l).symm w)) (fun w => f ((φ l).symm w)) z

namespace ConvergingDiscs

variable {X : NodalSurface 0} {φ : N → OpenPartialHomeomorph X.S ℂ} {f : X.S → V}
  {Y : ι → NodalSurface 0} {χ : ∀ i, N → OpenPartialHomeomorph (Y i).S ℂ} {F : ∀ i, (Y i).S → V} {c : ℝ}

/-- The smooth charts composed with a diffeomorphism. -/
private lemma smoothChart_trans {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M'] {φ : OpenPartialHomeomorph M' ℂ}
    (hφ : SmoothChart φ) (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) :
    SmoothChart (g.toHomeomorph.toOpenPartialHomeomorph.trans φ) := by
  refine ⟨fun y hy => ?_, fun w hw => ?_⟩
  · have hy' : g y ∈ φ.source := by simpa using hy
    exact ContMDiffAt.comp y (g := φ) (f := g) (hφ.smooth _ hy') g.contMDiffAt
  · have hw' : w ∈ φ.target := by simpa using hw
    exact ContMDiffAt.comp w (g := g.symm) g.symm.contMDiffAt (hφ.smooth_symm w hw')

/-- The transported structure in a disc: `De ∘ i ∘ De⁻¹`. -/
private lemma readE_pushJ_eq {Y₀ : NodalSurface 0} {φ : OpenPartialHomeomorph X.S ℂ} {χ : OpenPartialHomeomorph Y₀.S ℂ}
    (hφ : HolChart X.j φ) (hφt : closedBall 0 1 ⊆ φ.target) (hχ : HolChart Y₀.j χ)
    (hχt : closedBall 0 1 ⊆ χ.target) (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y₀.S X.S ∞) (e : ℂ ≃ₜ ℂ)
    (h1 : ∀ w ∈ closedBall (0 : ℂ) (3 / 8), Φ (χ.symm w) ∈ φ.source ∧ φ (Φ (χ.symm w)) = e w)
    (h2 : ∀ z ∈ closedBall (0 : ℂ) (1 / 4), e.symm z ∈ ball (0 : ℂ) (3 / 8)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 4)) :
    readE φ (pushJ Φ Y₀.j).J w = (fderiv ℝ e (e.symm w)).comp (nodeBel_Jc.comp (fderiv ℝ e.symm w)) := by
  have hb : closedBall (0 : ℂ) (3 / 8) ⊆ closedBall 0 1 := closedBall_subset_closedBall (by norm_num)
  have hwt : w ∈ φ.target := hφt (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
  set u := e.symm w with hu
  have hub : u ∈ ball (0 : ℂ) (3 / 8) := h2 w (ball_subset_closedBall hw)
  have hut : u ∈ χ.target := hχt (hb (ball_subset_closedBall hub))
  set T := Φ.toHomeomorph.toOpenPartialHomeomorph.trans φ with hT
  have hTs : SmoothChart T := smoothChart_trans hφ.smoothChart Φ
  set y := χ.symm u with hy
  obtain ⟨k1, k2⟩ := h1 u (ball_subset_closedBall hub)
  have hyT : y ∈ T.source := by simpa [hT] using k1
  have eT : T y = w := by
    change φ (Φ y) = w
    rw [hy, k2, hu, e.apply_symm_apply]
  have eχ : χ y = u := χ.right_inv hut
  have h3 := readE_change hχ.smoothChart hTs Y₀.j.J (χ.map_target hut) hyT
  rw [eT, eχ, readE_of_holChart hχ hut] at h3
  have h4 : readE φ (pushJ Φ Y₀.j).J w = readE T Y₀.j.J w := readE_pushField hφ.smoothChart Φ Y₀.j.J hwt
  rw [h4, h3]
  have d1 : (fun z => T (χ.symm z)) =ᶠ[𝓝 u] e := by
    filter_upwards [isOpen_ball.mem_nhds hub] with z hz using (h1 z (ball_subset_closedBall hz)).2
  have d2 : (fun z => χ (T.symm z)) =ᶠ[𝓝 w] e.symm := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have a1 := h2 z (ball_subset_closedBall hz)
    obtain ⟨a2, a3⟩ := h1 _ (ball_subset_closedBall a1)
    rw [e.apply_symm_apply] at a3
    have a4 : T.symm z = χ.symm (e.symm z) := by
      change Φ.symm (φ.symm z) = _
      have a5 := φ.left_inv a2
      rw [a3] at a5
      rw [a5]; exact Φ.symm_apply_apply _
    change χ (T.symm z) = _
    rw [a4, χ.right_inv (hχt (hb (ball_subset_closedBall a1)))]
  rw [d1.fderiv_eq, d2.fderiv_eq]

/-- **Almost all `Y_i` are diffeomorphic to `X`**, by maps which send `y` to `x` if `f_i(y) = f(x)`, and the transported complex
structures converge to that of `X`. -/
theorem exists_diffeo [Nonempty X.S] (H : ConvergingDiscs 𝓁 X φ f Y χ F c) :
    ∃ k : ι → AlmostComplexStructure E2 X.S, Tendsto k 𝓁 (𝓝 X.j) ∧ ∀ᶠ i in 𝓁,
      ∃ Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Y i).S X.S ∞, IsHolDiffeo Φ (Y i).j (k i) ∧
        ∀ y x, F i y = f x → Φ y = x := by
  classical
  obtain ⟨π, hπ, hπs⟩ := exists_smooth_retraction_normed H.smooth H.injective H.immersion
  have hbt : ∀ l, ball (0 : ℂ) 1 ⊆ (φ l).target := fun l => ball_subset_closedBall.trans (H.target l)
  -- the values converge
  have hval : ∀ l, ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun p : ι × ℂ => F p.1 ((χ p.1 l).symm p.2)) (𝓁 ×ˢ 𝓝 z)
      (𝓝 (f ((φ l).symm z))) := fun l z hz => (H.conv l z hz).tendsto_zero
  -- the maps `π ∘ f_i` in the discs
  have hψ : ∀ l, ∀ z ∈ ball (0 : ℂ) 1,
      PointJetConv ⊤ 𝓁 (fun i w => φ l (π (F i ((χ i l).symm w)))) (fun w => w) z := fun l z hz => by
    have hsrc : (φ l).symm z ∈ (φ l).source := (φ l).map_target (hbt l hz)
    have h1 : ∀ᶠ v in 𝓝 (f ((φ l).symm z)), ContDiffAt ℝ ∞ (fun v => φ l (π v)) v := by
      have h2 : ContinuousAt π (f ((φ l).symm z)) := (hπs _).self_of_nhds.continuousAt
      have h3 := h2.preimage_mem_nhds ((φ l).open_source.mem_nhds (by rw [hπ]; exact hsrc))
      filter_upwards [hπs ((φ l).symm z), h3] with v hv hv'
      rw [← contMDiffAt_iff_contDiffAt]
      exact ContMDiffAt.comp v (g := φ l) (f := π) ((H.hol l).smooth _ hv') hv
    refine (PointJetConv.smooth_comp (g := fun w => f ((φ l).symm w)) h1 (H.conv l z hz)).congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hπ, (φ l).right_inv (hbt l hw)]
  choose e he1 he2 he3 he4 using fun l => exists_patched_homeomorph (l := 𝓁) (r := 3 / 4) (by norm_num)
    (h := fun i w => φ l (π (F i ((χ i l).symm w)))) fun z hz =>
      hψ l z (closedBall_subset_ball (by norm_num) hz)
  have hr : (3 / 4 : ℝ) / 2 = 3 / 8 := by norm_num
  rw [hr] at he2
  -- the conditions which hold for almost all `i`
  have hA : ∀ᶠ i in 𝓁, ∀ l, ∀ w ∈ closedBall (0 : ℂ) (3 / 8),
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E2) ∞ π (F i ((χ i l).symm w)) ∧ π (F i ((χ i l).symm w)) ∈ (φ l).source ∧
        ‖F i ((χ i l).symm w) - f (π (F i ((χ i l).symm w)))‖ < c / 2 := by
    refine Filter.eventually_all.2 fun l => ?_
    refine eventually_forall_mem_of_prod (isCompact_closedBall _ _) fun z hz => ?_
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
    have hsrc : (φ l).symm z ∈ (φ l).source := (φ l).map_target (hbt l hz1)
    have h2 : ContinuousAt π (f ((φ l).symm z)) := (hπs _).self_of_nhds.continuousAt
    have h3 : ∀ᶠ v in 𝓝 (f ((φ l).symm z)), π v ∈ (φ l).source :=
      h2.preimage_mem_nhds ((φ l).open_source.mem_nhds (by rw [hπ]; exact hsrc))
    have h4 : ContinuousAt (fun v => ‖v - f (π v)‖) (f ((φ l).symm z)) :=
      (continuousAt_id.sub (H.smooth.continuous.continuousAt.comp h2)).norm
    have h5 : ∀ᶠ v in 𝓝 (f ((φ l).symm z)), ‖v - f (π v)‖ < c / 2 := h4.preimage_mem_nhds (isOpen_Iio.mem_nhds (show ‖_ - f (π _)‖ < c / 2 by
      rw [hπ, sub_self, norm_zero]; exact half_pos H.pos))
    exact (hval l z hz1).eventually ((hπs _).and (h3.and h5))
  have hC : ∀ᶠ i in 𝓁, ∀ l, ∀ z ∈ closedBall (0 : ℂ) (1 / 4), (e l i).symm z ∈ ball (0 : ℂ) (3 / 8) := by
    refine Filter.eventually_all.2 fun l => ?_
    refine eventually_forall_mem_of_prod (isCompact_closedBall _ _) fun z hz => ?_
    exact (he4 l z).tendsto_zero.eventually
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz))
  have hE : ∀ᶠ i in 𝓁, ∀ l, ∀ z ∈ closedBall (0 : ℂ) (3 / 8), e l i z = φ l (π (F i ((χ i l).symm z))) :=
    Filter.eventually_all.2 he2
  have hin : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → z ∈ closedBall (0 : ℂ) (3 / 8) := fun hz =>
    ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  have hin1 : closedBall (0 : ℂ) (3 / 8) ⊆ closedBall 0 1 := closedBall_subset_closedBall (by norm_num)
  -- the diffeomorphisms
  have key : ∀ᶠ i in 𝓁, ∃ Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Y i).S X.S ∞, ∀ y, Φ y = π (F i y) := by
    filter_upwards [hA, hC, hE] with i hA hC hE
    have hinj : Injective fun y => π (F i y) := by
      intro y y' hyy
      change π (F i y) = π (F i y') at hyy
      obtain ⟨l, w, hw, rfl⟩ := H.cover' i y
      obtain ⟨l', w', hw', rfl⟩ := H.cover' i y'
      have a1 := (hA l w (hin hw)).2.2
      have a2 := (hA l' w' (hin hw')).2.2
      rw [← hyy, norm_sub_rev] at a2
      have a3 := norm_sub_le_norm_sub_add_norm_sub (F i ((χ i l).symm w))
        (f (π (F i ((χ i l).symm w)))) (F i ((χ i l').symm w'))
      obtain ⟨w₁, hw₁, h1⟩ := H.sep i l w hw _ (show _ < c by linarith)
      rw [← h1] at hyy ⊢
      have a4 : e l i w = e l i w₁ := by rw [hE l w (hin hw), hE l w₁ hw₁, hyy]
      rw [(e l i).injective a4]
    have hrep : ∀ l, ∀ z ∈ closedBall (0 : ℂ) (1 / 4),
        π (F i ((χ i l).symm ((e l i).symm z))) = (φ l).symm z := fun l z hz => by
      have a1 := ball_subset_closedBall (hC l z hz)
      have a2 := hE l _ a1
      rw [(e l i).apply_symm_apply] at a2
      have a3 := (φ l).left_inv (hA l _ a1).2.1
      rw [← a2] at a3
      exact a3.symm
    have hsurj : Surjective fun y => π (F i y) := fun x => by
      obtain ⟨l, z, hz, rfl⟩ := H.cover x
      exact ⟨_, hrep l z (ball_subset_closedBall hz)⟩
    let Ψ := Equiv.ofBijective _ ⟨hinj, hsurj⟩
    refine ⟨{ toEquiv := Ψ, contMDiff_toFun := fun y => ?_, contMDiff_invFun := fun x => ?_ }, fun y => rfl⟩
    · obtain ⟨l, w, hw, rfl⟩ := H.cover' i y
      exact ContMDiffAt.comp _ (g := π) (hA l w (hin hw)).1 (H.smooth' i).contMDiffAt
    · obtain ⟨l, z, hz, rfl⟩ := H.cover x
      have hzt : z ∈ (φ l).target := H.target l (hin1 (hin hz))
      have a0 : (φ l) ((φ l).symm z) = z := (φ l).right_inv hzt
      have hut := H.target' i l (hin1 (ball_subset_closedBall (hC l z (ball_subset_closedBall hz))))
      have a1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => (χ i l).symm ((e l i).symm (φ l x))) ((φ l).symm z) := by
        refine ContMDiffAt.comp _ (g := (χ i l).symm) (f := fun x => (e l i).symm (φ l x)) (I' := 𝓘(ℝ, ℂ))
          ((H.hol' i l).smooth_symm _ (by rw [a0]; exact hut)) ?_
        exact ContMDiffAt.comp _ (g := (e l i).symm) (f := φ l) (I' := 𝓘(ℝ, ℂ))
          (he1 l i).2.1.contDiffAt.contMDiffAt ((H.hol l).smooth _ ((φ l).map_target hzt))
      refine a1.congr_of_eventuallyEq ?_
      have a2 := (φ l).continuousAt ((φ l).map_target hzt)
      filter_upwards [(φ l).open_source.mem_nhds ((φ l).map_target hzt),
        a2.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [a0]; exact hz))] with x hx hx'
      refine Ψ.injective ((Ψ.apply_symm_apply x).trans ?_)
      exact ((hrep l _ (ball_subset_closedBall hx')).trans ((φ l).left_inv hx)).symm
  let k : ι → AlmostComplexStructure E2 X.S := fun i =>
    if h : ∃ Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Y i).S X.S ∞, ∀ y, Φ y = π (F i y) then pushJ h.choose (Y i).j
    else X.j
  refine ⟨k, tendsto_acs_of_pointJetConv fun x => ?_, ?_⟩
  · obtain ⟨l, z, hz, rfl⟩ := H.cover x
    have hzt : z ∈ (φ l).target := H.target l (hin1 (hin hz))
    refine pointJetConv_readE_change (H.hol l).smoothChart (smoothChart_chartAt _) ((φ l).map_target hzt)
      (mem_chart_source E2 _) ?_
    rw [(φ l).right_inv hzt]
    have b1 := (he3 l z).fderiv_top.comp (f := fun i => (e l i).symm) (g := fun z => z) (he4 l z)
    have b2 := (PointJetConv.const (N := ⊤) (l := 𝓁) (y := z) (g := fun _ : ℂ => nodeBel_Jc)
      (Eventually.of_forall fun _ => contDiffAt_const)).clm_comp (he4 l z).fderiv_top
    refine (b1.clm_comp b2).congr ?_ ?_
    · have c1 : ∀ᶠ p : ι × ℂ in 𝓁 ×ˢ 𝓝 z, p.2 ∈ ball (0 : ℂ) (1 / 4) :=
        tendsto_snd.eventually (isOpen_ball.mem_nhds hz)
      filter_upwards [c1, tendsto_fst.eventually hA, tendsto_fst.eventually hC, tendsto_fst.eventually hE,
        tendsto_fst.eventually key] with p hp hA hC hE hk
      have hkp : k p.1 = pushJ hk.choose (Y p.1).j := dif_pos hk
      rw [hkp]
      exact readE_pushJ_eq (H.hol l) (H.target l) (H.hol' p.1 l) (H.target' p.1 l) hk.choose (e l p.1)
        (fun w hw => by
          rw [hk.choose_spec]
          exact ⟨(hA l w hw).2.1, (hE l w hw).symm⟩) (hC l) hp
    · filter_upwards [(φ l).open_target.mem_nhds hzt] with w hw
      have : fderiv ℝ (fun z : ℂ => z) w = ContinuousLinearMap.id ℝ ℂ := fderiv_id
      rw [readE_of_holChart (H.hol l) hw]
      simp only [this, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  · filter_upwards [key] with i hi
    have hk : k i = pushJ hi.choose (Y i).j := dif_pos hi
    refine ⟨hi.choose, ?_, fun y x hyx => by rw [hi.choose_spec, hyx, hπ]⟩
    rw [hk]
    exact (isHolDiffeo_pushJ_symm hi.choose.symm (Y i).j).symm

end ConvergingDiscs

end GWMemoir.General
