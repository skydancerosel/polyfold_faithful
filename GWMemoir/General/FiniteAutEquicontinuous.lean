import GWMemoir.General.FiniteAutEnergy

/-!
# The holomorphic self-maps of a component with a holomorphic form are equicontinuous

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.2, 1.3 (p. 3).

Let `α ≠ 0` be a holomorphic form on a component `C` with local primitives `P_y`.  Around `q ∈ C`
there is a small disc such that `|P_q - P_q(q)|` is bounded below on its boundary.  The functions
`P_q ∘ f` have bounded derivatives, with a bound which does not depend on the injective holomorphic
map `f : C → C`; so `f` maps a small disc around `y`, of a size which does not depend on `f`, into
the disc around `q`, if `f(y)` is close to `q`.

* `exists_barrier`: the disc around `q`; `mapsTo_of_barrier`: the argument with the boundary.
* **`equicontinuity`**: for neighbourhoods `W q` of the points `q ∈ C` there are a finite set
  `T ⊆ C` and at each `y ∈ C` a neighbourhood `U` such that every `f` maps `U` into some `W q`,
  `q ∈ T`.
* **`exists_close_pair`**: an infinite family of such maps contains two which are different on `C`
  and such that `f(x)`, `g(x)` lie in a common set `W q` for every `x ∈ C`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Complex (I)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {p : X.S} {P : X.S → X.S → ℂ}

/-! ## 1. The argument with the boundary of a disc -/

/-- **A disc `O` around `q` with closure in `K`** such that `|P_q - P_q(q)| ≥ 2 η` on `K \ O`, and a
neighbourhood `N` of `q` on which it is less than `η`. -/
structure Barrier (P : X.S → X.S → ℂ) (p q : X.S) (W N O K : Set X.S) (η : ℝ) : Prop where
  nhds : N ∈ 𝓝 q
  isOpen : IsOpen O
  isClosed : IsClosed K
  sub : O ⊆ K
  subW : K ⊆ W
  prim : ∀ x ∈ K, x ∈ connectedComponent p ∧ IsPrimAt P q x
  subN : N ⊆ O
  small : ∀ x ∈ N, ‖P q x - P q q‖ < η
  large : ∀ x ∈ K, ‖P q x - P q q‖ < 2 * η → x ∈ O

theorem exists_barrier (hP : LocalForm X p P) (hne : ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y)
    {q : X.S} (hq : q ∈ connectedComponent p) {W : Set X.S} (hW : W ∈ 𝓝 q) :
    ∃ N O K η, Barrier P p q W N O K η := by
  obtain ⟨φ, hφ, hqs, h0, R, hR, hRt, hRp⟩ := exists_disc hP hq hW
  have hs0 : φ.symm 0 = q := by rw [← h0, φ.left_inv hqs]
  set A : ℂ → ℂ := fun w => P q (φ.symm w) with hA
  have hA0 : A 0 = P q q := by rw [hA]; dsimp only; rw [hs0]
  have han : ∀ w ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ A w := fun w hw =>
    analyticAt_prim hP hφ (hRt hw) (hRp w hw).1 (hRp w hw).2.1
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), A w ≠ A 0 := by
    refine ((han 0 (mem_closedBall_self hR.le)).eventually_eq_or_eventually_ne
      analyticAt_const).resolve_left fun h => hne q hq ?_
    rw [← h0] at h
    filter_upwards [φ.open_source.mem_nhds hqs, (φ.continuousAt hqs).eventually h] with x hx hx1
    rw [hA] at hx1
    dsimp only at hx1
    rwa [φ.left_inv hx, φ.left_inv hqs] at hx1
  obtain ⟨s', hs', h2⟩ := nhds_basis_closedBall.eventually_iff.1 (eventually_nhdsWithin_iff.1 h1)
  set s := min s' R with hs
  have hspos : 0 < s := lt_min hs' hR
  have hsR : closedBall (0 : ℂ) s ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hst : closedBall (0 : ℂ) s ⊆ φ.target := hsR.trans hRt
  have hcont : ContinuousOn (fun w => ‖A w - A 0‖) (sphere 0 s) := fun w hw =>
    ((han w (hsR (sphere_subset_closedBall hw))).continuousAt.sub
      continuousAt_const).norm.continuousWithinAt
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : ℂ) s).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hspos.le) hcont
  set η := ‖A w₀ - A 0‖ / 2 with hη
  have hηpos : 0 < η := by
    have h3 : A w₀ ≠ A 0 := by
      refine h2 (closedBall_subset_closedBall (min_le_left _ _) (sphere_subset_closedBall hw₀)) ?_
      rintro rfl
      rw [mem_sphere, dist_self] at hw₀
      exact hspos.ne hw₀
    have := norm_pos_iff.2 (sub_ne_zero.2 h3)
    positivity
  have hO : IsOpen (φ.source ∩ φ ⁻¹' ball 0 s) := φ.isOpen_inter_preimage isOpen_ball
  refine ⟨(φ.source ∩ φ ⁻¹' ball 0 s) ∩ {x | ‖P q x - P q q‖ < η}, φ.source ∩ φ ⁻¹' ball 0 s,
    φ.symm '' closedBall 0 s, η, ?_, hO, ?_, ?_, ?_, ?_, inter_subset_left, fun x hx => hx.2, ?_⟩
  · refine inter_mem (hO.mem_nhds ⟨hqs, by rw [mem_preimage, h0]; exact mem_ball_self hspos⟩) ?_
    have h3 : ContinuousAt (fun x => ‖P q x - P q q‖) q :=
      ((hP.hol q hq).continuousAt.sub continuousAt_const).norm
    exact h3.eventually_lt continuousAt_const (by rw [sub_self, norm_zero]; exact hηpos)
  · exact ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (φ.continuousOn_symm.mono hst)).isClosed
  · exact fun x hx => ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (hRp w (hsR hw)).2.2
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨(hRp w (hsR hw)).1, (hRp w (hsR hw)).2.1⟩
  · rintro _ ⟨w, hw, rfl⟩ hlt
    refine ⟨φ.map_target (hst hw), ?_⟩
    rw [mem_preimage, φ.right_inv (hst hw)]
    by_contra hcon
    have h3 : w ∈ sphere (0 : ℂ) s := by
      rw [mem_ball, not_lt] at hcon
      exact mem_sphere.2 (le_antisymm (mem_closedBall.1 hw) hcon)
    have h4 : ‖A w₀ - A 0‖ ≤ ‖A w - A 0‖ := hmin h3
    have h5 : ‖A w - A 0‖ < 2 * η := by rw [hA0]; exact hlt
    rw [hη] at h5
    linarith

/-- **A disc on which `f^*α` is small stays inside the barrier.** -/
theorem mapsTo_of_barrier (hP : LocalForm X p P) {q : X.S} {W N O K : Set X.S} {η : ℝ}
    (hB : Barrier P p q W N O K η) {f : X.S → X.S} (hf : IsCompMap X p f)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {a : ℂ} {δ k : ℝ} (hδ : 0 < δ)
    (hk : 0 ≤ k) (hkδ : k * δ < η) (hDt : ball a δ ⊆ φ.target)
    (hDC : ∀ z ∈ ball a δ, φ.symm z ∈ connectedComponent p)
    (hb : ∀ z ∈ ball a δ, ‖pullCoeff P f φ z‖ ≤ k) (ha : f (φ.symm a) ∈ N) :
    ∀ z ∈ ball a δ, f (φ.symm z) ∈ O := by
  have haD : a ∈ ball a δ := mem_ball_self hδ
  have hFc : ContinuousOn (fun z => f (φ.symm z)) (ball a δ) :=
    hf.cont.comp_continuousOn (φ.continuousOn_symm.mono hDt)
  -- the primitive of the coefficient on the disc
  obtain ⟨H, hH⟩ := (DifferentiableOn.isExactOn_ball (f := pullCoeff P f φ) (c := a) (r := δ)
    fun z hz => (differentiableAt_pullCoeff hP hf hφ (hDt hz) (hDC z hz)).differentiableWithinAt)
  have hHb : ∀ z ∈ ball a δ, ‖H z - H a‖ ≤ k * δ := fun z hz => by
    have h1 := (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hH w hw).hasDerivWithinAt) hb haD hz
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hk)
    rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
  set g : ℂ → ℂ := fun z => P q (f (φ.symm z)) with hg
  set V : Set ℂ := ball a δ ∩ (fun z => f (φ.symm z)) ⁻¹' O with hV
  have hVo : IsOpen V := hFc.isOpen_inter_preimage isOpen_ball hB.isOpen
  have haV : a ∈ V := ⟨haD, hB.subN ha⟩
  set V₀ := connectedComponentIn V a with hV₀
  have hV₀o : IsOpen V₀ := hVo.connectedComponentIn
  have hV₀c : IsPreconnected V₀ := isPreconnected_connectedComponentIn
  have hV₀V : V₀ ⊆ V := connectedComponentIn_subset _ _
  have haV₀ : a ∈ V₀ := mem_connectedComponentIn haV
  have hprim : ∀ z ∈ ball a δ, f (φ.symm z) ∈ K → AnalyticAt ℂ g z ∧
      deriv g z = pullCoeff P f φ z := fun z hz hzK =>
    ⟨analyticAt_pull hP hf hφ (hDt hz) (hDC z hz) (hB.prim _ hzK).2,
      (pullCoeff_eq hf (hDt hz) (hB.prim _ hzK).2).symm⟩
  have hgb : ∀ z ∈ V₀, ‖g z - g a‖ ≤ k * δ := fun z hz => by
    have h1 : ∀ w ∈ V₀, HasDerivAt (fun w => g w - H w) 0 w := fun w hw => by
      obtain ⟨hw1, hw2⟩ := hV₀V hw
      obtain ⟨h2, h3⟩ := hprim w hw1 (hB.sub hw2)
      have h4 := h2.differentiableAt.hasDerivAt.sub (hH w hw1)
      rwa [h3, sub_self] at h4
    have h2 := hV₀o.is_const_of_deriv_eq_zero hV₀c
      (fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt) (fun w hw => (h1 w hw).deriv)
      hz haV₀
    have h3 : g z - g a = H z - H a := by linear_combination h2
    rw [h3]; exact hHb z (hV₀V hz).1
  have hsub : ball a δ ⊆ V₀ := by
    refine (convex_ball a δ).isPreconnected.subset_of_closure_inter_subset hV₀o ⟨a, haD, haV₀⟩ ?_
    rintro z ⟨hz, hzD⟩
    have hfr := mem_closure_iff_frequently.1 hz
    have hcz : ContinuousAt (fun z => f (φ.symm z)) z := hFc.continuousAt (isOpen_ball.mem_nhds hzD)
    have hzK : f (φ.symm z) ∈ K := hB.isClosed.mem_of_frequently_of_tendsto
      (hfr.mono fun w hw => hB.sub (hV₀V hw).2) hcz
    have hgz : ‖g z - g a‖ ≤ k * δ :=
      (isClosed_Iic (a := k * δ)).mem_of_frequently_of_tendsto (hfr.mono fun w hw => hgb w hw)
        (((hprim z hzD hzK).1.continuousAt.sub continuousAt_const).norm)
    have hzO : f (φ.symm z) ∈ O := by
      refine hB.large _ hzK ?_
      have h1 := hB.small _ ha
      calc ‖P q (f (φ.symm z)) - P q q‖ = ‖(g z - g a) + (P q (f (φ.symm a)) - P q q)‖ := by
            rw [hg]; congr 1; ring
        _ ≤ ‖g z - g a‖ + ‖P q (f (φ.symm a)) - P q q‖ := norm_add_le _ _
        _ < 2 * η := by linarith
    have h2 : IsPreconnected (insert z V₀) := hV₀c.subset_closure (subset_insert _ _)
      (insert_subset hz subset_closure)
    have hzV : z ∈ V := ⟨hzD, hzO⟩
    exact h2.subset_connectedComponentIn (mem_insert_of_mem _ haV₀)
      (insert_subset hzV hV₀V) (mem_insert _ _)
  exact fun z hz => (hV₀V (hsub hz)).2

/-! ## 2. Equicontinuity and two maps which are close -/

/-- **Equicontinuity of the injective holomorphic self-maps of a component with a holomorphic
form.** -/
theorem equicontinuity (hP : LocalForm X p P) (hne : ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y)
    {W : X.S → Set X.S} (hW : ∀ q ∈ connectedComponent p, W q ∈ 𝓝 q) :
    ∃ T : Finset X.S, (∀ q ∈ T, q ∈ connectedComponent p) ∧ ∀ y ∈ connectedComponent p,
      ∃ U ∈ 𝓝 y, ∀ f, IsCompMap X p f → ∃ q ∈ T, MapsTo f U (W q) := by
  classical
  have hb := fun q : connectedComponent p => exists_barrier hP hne q.2 (hW q.1 q.2)
  choose N O K η hB using hb
  obtain ⟨T, hT⟩ := (isClosed_connectedComponent (x := p)).isCompact.elim_finite_subcover
    (fun q => interior (N q)) (fun q => isOpen_interior) fun y hy => mem_iUnion.2
      ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hB ⟨y, hy⟩).nhds⟩
  have hηpos : ∀ q, 0 < η q := fun q =>
    (norm_nonneg _).trans_lt ((hB q).small _ (mem_of_mem_nhds (hB q).nhds))
  refine ⟨T.image Subtype.val, fun q hq => ?_, fun y hy => ?_⟩
  · obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hq; exact q'.2
  obtain ⟨φ, hφ, hys, h0, R, hR, hRt, hRp⟩ := exists_disc hP hy univ_mem
  have hsub : ball (0 : ℂ) (2 * (R / 2)) ⊆ closedBall 0 R := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact ball_subset_closedBall
  obtain ⟨k, hk0, hk⟩ := exists_coeff_bound hP hφ (half_pos hR) (hsub.trans hRt)
    fun z hz => (hRp z (hsub hz)).1
  obtain ⟨δ, ⟨hδη, hδR⟩, hδ⟩ : ∃ δ, ((∀ q ∈ T, k * δ < η q) ∧ δ < R / 2) ∧ δ ∈ Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ q ∈ T, k * δ < η q) ∧ δ < R / 2 := by
      refine ((Finset.eventually_all T).2 fun q _ => ?_).and (eventually_lt_nhds (half_pos hR))
      have h2 : ContinuousAt (fun δ : ℝ => k * δ) 0 := by fun_prop
      exact h2.eventually_lt continuousAt_const (by rw [mul_zero]; exact hηpos q)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hδ' : (0 : ℝ) < δ := hδ
  have hδs : ball (0 : ℂ) δ ⊆ ball 0 (R / 2) := ball_subset_ball hδR.le
  have hδs' : ball (0 : ℂ) δ ⊆ closedBall 0 R :=
    hδs.trans ((ball_subset_ball (by linarith)).trans hsub)
  refine ⟨φ.source ∩ φ ⁻¹' ball 0 δ, (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hys, by rw [mem_preimage, h0]; exact mem_ball_self hδ'⟩, fun f hf => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.1 (hT (hf.maps hy))
  obtain ⟨hqT, hq⟩ := mem_iUnion.1 hq
  have key := mapsTo_of_barrier hP (hB q) hf hφ hδ' hk0 (hδη q hqT) (hδs'.trans hRt)
    (fun z hz => (hRp z (hδs' hz)).1) (fun z hz => hk f hf z (hδs hz))
    (by rw [← h0, φ.left_inv hys]; exact interior_subset hq)
  refine ⟨q, Finset.mem_image_of_mem _ hqT, fun x hx => (hB q).subW ((hB q).sub ?_)⟩
  have := key (φ x) hx.2
  rwa [φ.left_inv hx.1] at this

/-- **Two maps of an infinite family which are close to each other.** -/
theorem exists_close_pair (hP : LocalForm X p P)
    (hne : ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y)
    {W : X.S → Set X.S} (hW : ∀ q ∈ connectedComponent p, W q ∈ 𝓝 q) {ι : Type*}
    (F : ι → X.S → X.S) (hF : ∀ i, IsCompMap X p (F i))
    (hinf : (range fun i => (connectedComponent p).domRestrict (F i)).Infinite) :
    ∃ i j, (∃ x ∈ connectedComponent p, F i x ≠ F j x) ∧ ∀ x ∈ connectedComponent p,
      ∃ q ∈ connectedComponent p, F i x ∈ W q ∧ F j x ∈ W q := by
  classical
  obtain ⟨T, hTC, hT⟩ := equicontinuity hP hne hW
  have h1 : ∀ y : connectedComponent p, ∃ U ∈ 𝓝 y.1, ∀ f, IsCompMap X p f →
      ∃ q ∈ T, MapsTo f U (W q) := fun y => hT y.1 y.2
  choose U hU hUf using h1
  obtain ⟨Y, hY⟩ := (isClosed_connectedComponent (x := p)).isCompact.elim_finite_subcover
    (fun q => interior (U q)) (fun q => isOpen_interior) fun y hy => mem_iUnion.2
      ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hU ⟨y, hy⟩)⟩
  have h2 : ∀ i (y : Y), ∃ q : T, MapsTo (F i) (U y) (W q) := fun i y => by
    obtain ⟨q, hq, h⟩ := hUf y (F i) (hF i)
    exact ⟨⟨q, hq⟩, h⟩
  choose c hc using h2
  -- the map to the finite set of the choices
  obtain ⟨a, ha, b, hb, hab, hcab⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun r => if h : ∃ i, (connectedComponent p).domRestrict (F i) = r then c h.choose
      else Classical.choice ⟨c (hinf.nonempty.some_mem).choose⟩)
    (t := univ) (fun _ _ => mem_univ _) finite_univ
  have ha' : ∃ i, (connectedComponent p).domRestrict (F i) = a := ha
  have hb' : ∃ i, (connectedComponent p).domRestrict (F i) = b := hb
  simp only [dif_pos ha', dif_pos hb'] at hcab
  refine ⟨ha'.choose, hb'.choose, ?_, fun x hx => ?_⟩
  · by_contra hcon
    push Not at hcon
    refine hab ?_
    rw [← ha'.choose_spec, ← hb'.choose_spec]
    exact funext fun x => hcon x.1 x.2
  · obtain ⟨y, hy⟩ := mem_iUnion.1 (hY hx)
    obtain ⟨hyY, hy⟩ := mem_iUnion.1 hy
    refine ⟨c ha'.choose ⟨y, hyY⟩, hTC _ (c ha'.choose ⟨y, hyY⟩).2,
      hc _ ⟨y, hyY⟩ (interior_subset hy), ?_⟩
    rw [hcab]
    exact hc _ ⟨y, hyY⟩ (interior_subset hy)

end GWMemoir.General
