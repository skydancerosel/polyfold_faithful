import GWMemoir.ScSmoothHatAllFam

/-!
# Families of sc-operators: composition, restriction of the target, and agreement on `B`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4–§2.6 (families of
sc-operators depending on a finite-dimensional parameter, Theorem 2.49 and Theorem 2.55), for the
class `IsScFam` of `GWMemoir.ScSmoothHatAllFam`.

* `famC_local_bound`: the operator norms of a family in `FamC` are bounded near every point of
  `B` (continuity of `(a, y) ↦ S(a) y` at `(a₀, 0)`).
* **`hasFDerivAt_famApply`**: the product rule for `a ↦ S(a) y(a)`, `S` strongly continuous and
  `y` differentiable, when `a ↦ S(a) y(a₀)` is differentiable; the parameter space is
  finite-dimensional, so `a ↦ S(a) ∘ Dy(a₀)` is continuous in the operator norm
  (`continuousAt_clm_apply`).
* **`IsScFam.comp`**: the composition `a ↦ S(a) ∘ T(a)` of two families in the class `IsScFam n`
  is in the class; the derivative family is `(a, b) ↦ S'(a, b) ∘ T(a) + S(a) ∘ T'(a, b)`.
* `IsScFam.congr`: the class depends only on the values on the open set `B`; `IsScFam.mono`:
  restriction to a smaller set of parameters.
* **`IsScFam.codRestrict`**: a family with values in an sc-subspace `S` over `B` is in the class
  as a family into `S` (the derivatives stay in the closed subspace).
* `famMap_comp_isScSmooth`: the corresponding statement for sc-smooth maps.
-/

open Set Filter Topology Polyfold

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The product rule for a strongly continuous family -/

section Product

variable {W V V' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **A local bound for a strongly continuous family**: if `(a, y) ↦ S(a) y` is continuous on
`B × V`, `B` open, then `‖S(a)‖ ≤ K` near every point of `B`. -/
lemma famC_local_bound (S : W → V →L[ℝ] V') {B : Set W} (hB : IsOpen B)
    (hS : ContinuousOn (fun p : W × V => S p.1 p.2) (B ×ˢ univ)) {a₀ : W} (ha₀ : a₀ ∈ B) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ a in 𝓝 a₀, ∀ y, ‖S a y‖ ≤ K * ‖y‖ := by
  have hmem : ((a₀, (0 : V)) : W × V) ∈ B ×ˢ (univ : Set V) := ⟨ha₀, mem_univ _⟩
  have hc : ContinuousAt (fun p : W × V => S p.1 p.2) (a₀, 0) :=
    hS.continuousAt ((hB.prod isOpen_univ).mem_nhds hmem)
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨2 / ε, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds a₀ hε] with a ha y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, norm_zero, norm_zero, mul_zero]
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  set t := ε / 2 / ‖y‖
  have ht : 0 < t := by positivity
  have hty : ‖t • y‖ = ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    simp only [t]; field_simp
  have hd : dist ((a, t • y) : W × V) (a₀, 0) < ε := by
    rw [Prod.dist_eq, dist_zero_right, hty]
    exact max_lt ha (by linarith)
  have h1 := hb hd
  simp only [map_zero, dist_zero_right, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht] at h1
  have e : ‖S a y‖ = ‖y‖ * (2 / ε) * (t * ‖S a y‖) := by
    simp only [t]; field_simp
  rw [e]
  calc ‖y‖ * (2 / ε) * (t * ‖S a y‖) ≤ ‖y‖ * (2 / ε) * 1 :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
    _ = 2 / ε * ‖y‖ := by ring

/-- **The product rule for `a ↦ S(a) y(a)`**: `S` strongly continuous on `B × V`, `y`
differentiable at `a₀ ∈ B`, and `a ↦ S(a) y(a₀)` differentiable at `a₀`; the parameter space is
finite-dimensional. -/
theorem hasFDerivAt_famApply [FiniteDimensional ℝ W] (S : W → V →L[ℝ] V') {B : Set W}
    (hB : IsOpen B) (hS : ContinuousOn (fun p : W × V => S p.1 p.2) (B ×ˢ univ)) {a₀ : W}
    (ha₀ : a₀ ∈ B) {y : W → V} {Ly : W →L[ℝ] V} (hy : HasFDerivAt y Ly a₀)
    {LS : W →L[ℝ] V'} (hSd : HasFDerivAt (fun a => S a (y a₀)) LS a₀) :
    HasFDerivAt (fun a => S a (y a)) (LS + (S a₀).comp Ly) a₀ := by
  obtain ⟨K, hK0, hK⟩ := famC_local_bound S hB hS ha₀
  -- `a ↦ S(a) ∘ Ly` is continuous at `a₀` in the operator norm
  have hf : ContinuousAt (fun a => (S a).comp Ly) a₀ := by
    refine continuousAt_clm_apply.2 fun h => ?_
    have hmem : ((a₀, Ly h) : W × V) ∈ B ×ˢ (univ : Set V) := ⟨ha₀, mem_univ _⟩
    have hc : ContinuousAt (fun p : W × V => S p.1 p.2) (a₀, Ly h) :=
      hS.continuousAt ((hB.prod isOpen_univ).mem_nhds hmem)
    exact hc.comp (f := fun a : W => (a, Ly h))
      (continuousAt_id.prodMk continuousAt_const)
  have h1 := hSd.isLittleO
  have h2 : (fun a => S a (y a - y a₀ - Ly (a - a₀))) =o[𝓝 a₀] fun a => a - a₀ := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hy.isLittleO
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hK] with a ha
    exact ha _
  have h3 : (fun a => ((S a).comp Ly - (S a₀).comp Ly) (a - a₀)) =o[𝓝 a₀] fun a => a - a₀ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun a => (S a).comp Ly - (S a₀).comp Ly) (𝓝 a₀) (𝓝 0) := by
      have := hf.tendsto.sub (tendsto_const_nhds (x := (S a₀).comp Ly))
      rwa [sub_self] at this
    filter_upwards [(ht.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hc)))] with a ha
    calc ‖((S a).comp Ly - (S a₀).comp Ly) (a - a₀)‖
        ≤ ‖(S a).comp Ly - (S a₀).comp Ly‖ * ‖a - a₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * ‖a - a₀‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
  refine HasFDerivAt.of_isLittleO (((h1.add h2).add h3).congr_left fun a => ?_)
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    add_apply, map_sub]
  abel

end Product

/-! ## 2. The composition of two families -/

section Comp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y Z : ScBanach}

/-- The continuity part of the composition. -/
lemma famC_comp {B : Set W} {S : W → ScOperator Y Z} {T : W → ScOperator X Y} (hS : FamC B S)
    (hT : FamC B T) : FamC B (fun a => (S a).comp (T a)) := fun m =>
  (hS m).comp (continuousOn_fst.prodMk (hT m)) fun _ hp => ⟨hp.1, mem_univ _⟩

/-- The derivative part of the composition. -/
lemma famD_comp [FiniteDimensional ℝ W] {B : Set W} (hB : IsOpen B) {S : W → ScOperator Y Z}
    {T : W → ScOperator X Y} {S' : W × W → ScOperator Y.shift Z}
    {T' : W × W → ScOperator X.shift Y} (hSC : FamC B S) (hSD : FamD B S S') (hTD : FamD B T T') :
    FamD B (fun a => (S a).comp (T a))
      (fun q => (S' q).comp (T q.1).shift + (S q.1).comp (T' q)) := by
  intro m ξ a ha
  obtain ⟨LT, hLT, hLTv⟩ := hTD m ξ a ha
  obtain ⟨LS, hLS, hLSv⟩ := hSD m (T a (m + 1) ξ) a ha
  have hSd : HasFDerivAt (fun a' => S a' m (T a m (X.incl m ξ))) LS a := by
    rw [← (T a).incl_comm]; exact hLS
  have h := hasFDerivAt_famApply (fun a' => S a' m) hB (hSC m) ha hLT hSd
  refine ⟨LS + (S a m).comp LT, h, fun b => ?_⟩
  rw [add_apply, ContinuousLinearMap.comp_apply, hLSv, hLTv]
  rfl

/-- **The composition of two families in the class is in the class** (finite-dimensional
parameter, open `B`): if `S : W → (Y → Z)` and `T : W → (X → Y)` are in `IsScFam n`, so is
`a ↦ S(a) ∘ T(a)`. -/
theorem IsScFam.comp : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {X Y Z : ScBanach} {B : Set W} {S : W → ScOperator Y Z}
    {T : W → ScOperator X Y}, IsOpen B → IsScFam n W Y Z B S → IsScFam n W X Y B T →
      IsScFam n W X Z B (fun a => (S a).comp (T a))
  | 0, _, _, _, _, _, _, _, _, _, _, _, hS, hT => famC_comp hS hT
  | n + 1, W, _, _, _, X, Y, Z, B, S, T, hB, hS, hT => by
    obtain ⟨hSC, S', hSD, hS'⟩ := hS
    obtain ⟨hTC, T', hTD, hT'⟩ := hT
    have hS0 : IsScFam (n + 1) W Y Z B S := ⟨hSC, S', hSD, hS'⟩
    have hT0 : IsScFam (n + 1) W X Y B T := ⟨hTC, T', hTD, hT'⟩
    have hBo : IsOpen (B ×ˢ (univ : Set W)) := hB.prod isOpen_univ
    have hfst : MapsTo (ContinuousLinearMap.fst ℝ W W) (B ×ˢ univ) B := fun q hq => hq.1
    have h1 : IsScFam n (W × W) X.shift Z (B ×ˢ univ) fun q => (S' q).comp (T q.1).shift :=
      IsScFam.comp hBo hS' ((hT0.of_succ.shift).comp_clm _ hfst)
    have h2 : IsScFam n (W × W) X.shift Z (B ×ˢ univ) fun q => (S q.1).comp (T' q) :=
      IsScFam.comp hBo (hS0.of_succ.comp_clm _ hfst) hT'
    exact ⟨famC_comp hSC hTC, _, famD_comp hB hSC hSD hTD, h1.add h2⟩

end Comp

/-! ## 3. Agreement on `B` -/

section Congr

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : ScBanach}

/-- **The class depends only on the values on the open set `B`.** -/
theorem IsScFam.congr : ∀ {n : ℕ} {B : Set W} {T₁ T₂ : W → ScOperator X Y}, IsOpen B →
    (∀ a ∈ B, T₁ a = T₂ a) → IsScFam n W X Y B T₁ → IsScFam n W X Y B T₂
  | 0, B, T₁, T₂, _, he, h => fun m =>
    (h m).congr fun p hp => by simp only [he p.1 hp.1]
  | n + 1, B, T₁, T₂, hB, he, h => by
    obtain ⟨hC, T', hD, h'⟩ := h
    refine ⟨fun m => (hC m).congr fun p hp => by simp only [he p.1 hp.1], T',
      fun m ξ a ha => ?_, h'⟩
    obtain ⟨L, hL, hLv⟩ := hD m ξ a ha
    refine ⟨L, hL.congr_of_eventuallyEq ?_, hLv⟩
    filter_upwards [hB.mem_nhds ha] with a' ha'
    rw [he a' ha']

/-- **Restriction to a smaller set of parameters.** -/
theorem IsScFam.mono : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Y : ScBanach} {B B' : Set W} {T : W → ScOperator X Y}, B' ⊆ B →
      IsScFam n W X Y B T → IsScFam n W X Y B' T
  | 0, _, _, _, _, _, _, _, _, hB, h => fun m =>
    (h m).mono (prod_mono hB subset_rfl)
  | n + 1, _, _, _, _, _, _, _, _, hB, h => by
    obtain ⟨hC, T', hD, h'⟩ := h
    exact ⟨fun m => (hC m).mono (prod_mono hB subset_rfl), T',
      fun m ξ a ha => hD m ξ a (hB ha), IsScFam.mono (prod_mono hB subset_rfl) h'⟩

end Congr

/-! ## 4. Restriction of the target to an sc-subspace -/

section CodRestrict

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X F : ScBanach}
  {S : Submodule ℝ (F 0)} (hS : F.IsScSubspace S)

/-- An sc-operator with values in the sc-subspace `S` on level `0`, as an sc-operator into `S`. -/
def scCodRestrict (T : ScOperator X F) (hT : ∀ x, T 0 x ∈ S) : ScOperator X (F.ofSubspace hS) where
  lvl n := (T n).codRestrict (F.levelSub S n) fun x => by
    rw [ScBanach.mem_levelSub, T.toBase_comm]
    exact hT _
  incl_comm n x := Subtype.ext (T.incl_comm n x)

lemma scCodRestrict_apply (T : ScOperator X F) (hT : ∀ x, T 0 x ∈ S) (n : ℕ) (x : X n) :
    (scCodRestrict hS T hT n x).1 = T n x := rfl

open Classical in
/-- **The family restricted to the target `S`** where it takes values in `S`, `0` elsewhere. -/
def famCodRestrict (T : W → ScOperator X F) (a : W) : ScOperator X (F.ofSubspace hS) :=
  if h : ∀ x, T a 0 x ∈ S then scCodRestrict hS (T a) h else ScOperator.zeroOp _ _

lemma famCodRestrict_apply {T : W → ScOperator X F} {a : W} (h : ∀ x, T a 0 x ∈ S) (n : ℕ)
    (x : X n) : (famCodRestrict hS T a n x).1 = T a n x := by
  simp only [famCodRestrict, dif_pos h]
  rfl

lemma famCodRestrict_eq {T : W → ScOperator X F} {a : W} (h : ∀ x, T a 0 x ∈ S) :
    famCodRestrict hS T a = scCodRestrict hS (T a) h := by
  simp only [famCodRestrict, dif_pos h]

/-- The derivative of a map with values in a closed subspace near `a` lies in the subspace. -/
lemma hasFDerivAt_mem_of_eventually {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Submodule ℝ V} (hP : IsClosed (P : Set V)) {f : W → V} {L : W →L[ℝ] V} {a : W}
    (hf : HasFDerivAt f L a) (hev : ∀ᶠ a' in 𝓝 a, f a' ∈ P) (b : W) : L b ∈ P := by
  have hl : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hf' : HasFDerivAt f L (a + (0 : ℝ) • b) := by rwa [zero_smul, add_zero]
  have hd := hf'.comp_hasDerivAt (0 : ℝ) hl
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  have hc : Tendsto (fun t : ℝ => a + t • b) (𝓝 0) (𝓝 a) := by
    have := hl.continuousAt.tendsto
    simpa using this
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), f (a + t • b) ∈ P := hc.eventually hev
  refine hP.mem_of_tendsto ht ?_
  have h0 : f (a + (0 : ℝ) • b) ∈ P := by
    rw [zero_smul, add_zero]; exact hev.self_of_nhds
  filter_upwards [nhdsWithin_le_nhds hev'] with t ht'
  rw [slope_def_module]
  exact P.smul_mem _ (P.sub_mem ht' h0)

/-- `HasFDerivAt` into a subspace, from `HasFDerivAt` of the values. -/
lemma hasFDerivAt_subtype_of {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Submodule ℝ V} {f : W → P} {L : W →L[ℝ] P} {a : W}
    (h : HasFDerivAt (fun a' => (f a' : V)) (P.subtypeL.comp L) a) : HasFDerivAt f L a := by
  refine HasFDerivAt.of_isLittleO ?_
  have h1 := h.isLittleO
  refine (Asymptotics.isLittleO_norm_left.1 ?_)
  refine (Asymptotics.isLittleO_norm_left.2 h1).congr_left fun a' => ?_
  rfl

/-- **Restriction of the target**: a family in the class with values in the sc-subspace `S` over
the open set `B` is in the class as a family into `S`. -/
theorem IsScFam.codRestrict : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : ScBanach} {B : Set W} {T : W → ScOperator X F}, IsOpen B →
    (∀ a ∈ B, ∀ x, T a 0 x ∈ S) → IsScFam n W X F B T →
      IsScFam n W X (F.ofSubspace hS) B (famCodRestrict hS T)
  | 0, W, _, _, X, B, T, _, hT, h => fun m => by
    have hind : Topology.IsInducing (fun x : F.levelSub S m => (x : F m)) :=
      Topology.IsInducing.subtypeVal
    refine hind.continuousOn_iff.2 ((h m).congr fun p hp => ?_)
    exact famCodRestrict_apply hS (hT p.1 hp.1) m p.2
  | n + 1, W, _, _, X, B, T, hB, hT, h => by
    obtain ⟨hC, T', hD, h'⟩ := h
    have hC' : FamC B (famCodRestrict hS T) := fun m => by
      have hind : Topology.IsInducing (fun x : F.levelSub S m => (x : F m)) :=
        Topology.IsInducing.subtypeVal
      refine hind.continuousOn_iff.2 ((hC m).congr fun p hp => ?_)
      exact famCodRestrict_apply hS (hT p.1 hp.1) m p.2
    -- the derivatives take values in `S`
    have hmemm : ∀ m (ξ : X (m + 1)), ∀ a ∈ B, ∀ b, T' (a, b) m ξ ∈ F.levelSub S m := by
      intro m ξ a ha b
      obtain ⟨L, hL, hLv⟩ := hD m ξ a ha
      rw [← hLv]
      refine hasFDerivAt_mem_of_eventually (F.isClosed_levelSub hS.isClosed m) hL ?_ b
      filter_upwards [hB.mem_nhds ha] with a' ha'
      rw [ScBanach.mem_levelSub, (T a').toBase_comm]
      exact hT a' ha' _
    have hT'm : ∀ q ∈ B ×ˢ (univ : Set W), ∀ x, T' q 0 x ∈ S := fun q hq x =>
      hmemm 0 x q.1 hq.1 q.2
    refine ⟨hC', famCodRestrict hS T', fun m ξ a ha => ?_,
      IsScFam.codRestrict (hB.prod isOpen_univ) hT'm h'⟩
    obtain ⟨L, hL, hLv⟩ := hD m ξ a ha
    have hLm : ∀ b, L b ∈ F.levelSub S m := fun b => by rw [hLv]; exact hmemm m ξ a ha b
    refine ⟨L.codRestrict _ hLm, hasFDerivAt_subtype_of ?_, fun b => ?_⟩
    · refine hL.congr_of_eventuallyEq ?_
      filter_upwards [hB.mem_nhds ha] with a' ha'
      exact famCodRestrict_apply hS (hT a' ha') m _
    · refine Subtype.ext ?_
      change L b = (famCodRestrict hS T' (a, b) m ξ).1
      rw [famCodRestrict_apply hS (hT'm (a, b) ⟨ha, mem_univ _⟩) m ξ, hLv]

end CodRestrict

/-! ## 5. Composition of the maps `(a, ξ) ↦ T(a) ξ` -/

section Maps

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {X Y Z : ScBanach}

/-- **`(a, ξ) ↦ S(a) T(a) ξ` is sc-smooth** on `B ⊕ X` for families `S`, `T` in the class
`IsScFam n` for every `n`, `B` open. -/
theorem famMap_comp_isScSmooth {B : Set W} (hB : IsOpen B) {S : W → ScOperator Y Z}
    {T : W → ScOperator X Y} (hS : ∀ n, IsScFam n W Y Z B S) (hT : ∀ n, IsScFam n W X Y B T) :
    IsScSmooth (famDom X B) (famMap fun a => (S a).comp (T a)) := fun n =>
  (IsScFam.comp hB (hS n) (hT n)).isSck hB

end Maps

end GWMemoir.Neck
