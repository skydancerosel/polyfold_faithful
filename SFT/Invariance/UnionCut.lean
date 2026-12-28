import SFT.Invariance.IndexCharts

/-!
# Forms along the unions `b_c ⊔ c₀`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

Let `B` be a building with one floor on `⨆ Y_c`, `c ∈ I`, let `c₀ ∈ I`, and let `D` be data at `B` with restrictions to the unions of the parts. Let `p` be a point of the chart at `B` near the centre and `q_T` the part of `p` for the union `T`.

* `PreChart.UnionFam`: the restrictions for all nonempty sets `T ⊆ I`, with the domains of the charts; `PreChart.UnionFam.Near`: the points `p` whose parts are defined; `PreChart.UnionFam.eventually_near`: this holds near the centre.
* `PreChart.UnionFam.cut c`: the extension by `0` of the forms along `Y_c ⊔ Y_{c₀}`, set to `0` on `Y_{c₀}`; `PreChart.UnionFam.cut_mem`: it maps the fibre over `q_{c,c₀}` to the fibre over `p`.
* **`PreChart.UnionFam.eq_sum_iff`**: a form `ξ` over `p` is `0` on `Y_{c₀}` and has the restrictions `v_c` to the unions `Y_c ⊔ Y_{c₀}` if and only if `ξ` is the sum of the extensions of the forms `v_c`, for forms `v_c` which are `0` on `Y_{c₀}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

variable [T2Space Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}

/-- The projection to the fibre, for another projection of the values, fixes the fibre. -/
theorem ChartData.FormData.gam_withPr {X : ChartData δ} (K : X.FormData) {Pr : RN X.N → Cx (RN X.N) →L[ℝ] Cx (RN X.N)} (h : IsCxProj J.Jtilde X.L.emb Pr) (q : X.O) {v : X.Fm 0} (hv : v ∈ K.model.fib q) : (K.withPr Pr h).model.gam q.1 v = v :=
  (K.withPr Pr h).model.gam_fib ((SetLike.ext_iff.1 (K.fib_withPr h q) v).2 hv)

/-- **The restrictions of the data `D` to all unions of the parts `Y_c`**, with the domains of the charts. -/
structure PreChart.UnionFam (D : PreChart δ B hB L R) (β : ℝ → ℝ) (hβ : IsCutoff β) where
  P : ∀ T : Set I, T.Nonempty → D.IndexPart T
  S : ∀ (T : Set I) (hT : T.Nonempty), (P T hT).𝔮.D'.Dom hβ

namespace PreChart.UnionFam

variable {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} (F : D.UnionFam β hβ) (S : D.Dom hβ)

/-- The union of the parts `T` as a part. -/
abbrev part (T : Set I) (hT : T.Nonempty) := (F.P T hT).𝔮

/-- The chart at the union of the parts `T`. -/
abbrev X (T : Set I) (hT : T.Nonempty) : ChartData δ := (F.part T hT).D'.chart (F.S T hT)

/-- The part of the point `p`. -/
def κ (T : Set I) (hT : T.Nonempty) (p : (D.chart S).Sp 0) : (F.X T hT).Sp 0 := (F.X T hT).retr ((F.part T hT).res p)

/-- The restriction of the forms. -/
abbrev res (T : Set I) (hT : T.Nonempty) : ScOperator (formSc N δ hB) (formSc N δ (F.P T hT).hC) := (F.part T hT).hR.resF (F.P T hT).hC hB N

/-- The extension of the forms by `0`. -/
abbrev ext (T : Set I) (hT : T.Nonempty) : ScOperator (formSc N δ (F.P T hT).hC) (formSc N δ hB) := (F.part T hT).hR.extForm (F.P T hT).hC hB N

/-- **The conditions on a point `p` near the centre.** -/
structure Near (p : (D.chart S).Sp 0) : Prop where
  zero : ∀ m, p.1.1 m = 0
  good : ∀ T hT, (F.part T hT).Good S p
  dom : ∀ T hT, (F.part T hT).res p ∈ (F.X T hT).retr.U

variable {F S}

theorem eventually_near (h0 : B.top = 0) : ∀ᶠ p in 𝓝 (D.chart S).center, F.Near S p := by
  classical
  have h1 : ∀ᶠ p in 𝓝 (D.chart S).center, ∀ T : {T : Set I // T.Nonempty}, (F.part T.1 T.2).Good S p := eventually_all.2 fun T => (F.part T.1 T.2).eventually_good S
  have h2 : ∀ᶠ p in 𝓝 (D.chart S).center, ∀ T : {T : Set I // T.Nonempty}, (F.part T.1 T.2).res p ∈ (F.X T.1 T.2).retr.U := eventually_all.2 fun T => by
    refine (F.part T.1 T.2).continuous_res.continuousAt.eventually (((F.part T.1 T.2).isOpen_retr_U (F.S T.1 T.2)).mem_nhds ?_)
    rw [(F.part T.1 T.2).res_center S (F.S T.1 T.2)]
    exact (F.X T.1 T.2).retr.retract_subset (F.X T.1 T.2).center_mem
  filter_upwards [h1, h2] with p a1 a2
  exact ⟨fun m => absurd (h0 ▸ m.2 : m.1 < 0) (Nat.not_lt_zero _), fun T hT => a1 ⟨T, hT⟩, fun T hT => a2 ⟨T, hT⟩⟩

/-- **The isomorphism of the part `T` of `Ψ(p)` with `Ψ(q_T)`.** -/
theorem Near.nonempty_pieceIso {p : (D.chart S).Sp 0} (h : F.Near S p) (hp : p ∈ (D.chart S).O) (T : Set I) (hT : T.Nonempty) : Nonempty ((F.part T hT).PieceIso S (F.S T hT) p (F.κ S T hT p)) :=
  PreChart.Part.nonempty_pieceIso _ ((F.part T hT).isPieceAt_retr S (F.S T hT) hp h.zero (h.good T hT) (h.dom T hT)) h.zero (h.good T hT) rfl

/-! ## 2. Values of restrictions and extensions -/

theorem mem_range {T : Set I} {hT : T.Nonempty} (x : (NodedSurface.sigma Y).S) : x ∈ range (F.P T hT).e ↔ x.1 ∈ T := by rw [(F.P T hT).range]; exact Iff.rfl

theorem res_ext (T : Set I) (hT : T.Nonempty) (v : (formSc N δ (F.P T hT).hC) 0) : F.res T hT 0 (F.ext T hT 0 v) = v := (F.part T hT).hR.resF_extForm _ _ _ _

/-- **A form is determined by its restrictions.** -/
theorem evF_eq {T : Set I} {hT : T.Nonempty} {ξ ξ' : (formSc N δ hB) 0} {x : (NodedSurface.sigma Y).S} (hx : x.1 ∈ T) (h : F.res T hT 0 ξ = F.res T hT 0 ξ') : evF 0 x ξ = evF 0 x ξ' := by
  obtain ⟨y, rfl⟩ := (F.mem_range (hT := hT) x).2 hx
  have h1 := (F.part T hT).hR.ev_resF (F.P T hT).hC hB 0 ξ y
  have h2 := (F.part T hT).hR.ev_resF (F.P T hT).hC hB 0 ξ' y
  rw [show (F.part T hT).hR.resF (F.P T hT).hC hB N 0 ξ = (F.part T hT).hR.resF (F.P T hT).hC hB N 0 ξ' from h] at h1
  have h3 := h1.symm.trans h2
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← (F.part T hT).hR.emb.tm_tinv y v]
  exact congrArg (fun A : E2 →L[ℝ] Cx (RN N) => A ((F.part T hT).hR.emb.tinv y v)) h3

theorem evF_eq_zero {T : Set I} {hT : T.Nonempty} {ξ : (formSc N δ hB) 0} {x : (NodedSurface.sigma Y).S} (hx : x.1 ∈ T) (h : F.res T hT 0 ξ = 0) : evF 0 x ξ = 0 :=
  (F.evF_eq (ξ' := 0) hx (h.trans (map_zero _).symm)).trans (map_zero _)

theorem res_eq {T : Set I} {hT : T.Nonempty} {ξ ξ' : (formSc N δ hB) 0} (h : ∀ x : (NodedSurface.sigma Y).S, x.1 ∈ T → evF 0 x ξ = evF 0 x ξ') : F.res T hT 0 ξ = F.res T hT 0 ξ' :=
  evF_ext fun y _ => ((F.part T hT).hR.ev_resF (F.P T hT).hC hB 0 ξ y).trans
    ((congrArg (fun A : E2 →L[ℝ] Cx (RN N) => A.comp (tm _ _ (F.P T hT).e y)) (h _ ((F.mem_range (hT := hT) _).1 ⟨y, rfl⟩))).trans ((F.part T hT).hR.ev_resF (F.P T hT).hC hB 0 ξ' y).symm)

theorem res_eq_zero {T : Set I} {hT : T.Nonempty} {ξ : (formSc N δ hB) 0} (h : ∀ x : (NodedSurface.sigma Y).S, x.1 ∈ T → evF 0 x ξ = 0) : F.res T hT 0 ξ = 0 :=
  (F.res_eq (ξ' := 0) fun x hx => (h x hx).trans (map_zero _).symm).trans (map_zero _)

variable (F) (c₀ : I)

/-- The set `{c, c₀}`. -/
abbrev pairSet (c : I) : Set I := {c, c₀}

omit [Fintype I] in
theorem pairSet_nonempty (c : I) : (pairSet c₀ c).Nonempty := ⟨c, Or.inl rfl⟩

/-- The difference with the part over `c₀`. -/
def offOp : ScOperator (formSc N δ hB) (formSc N δ hB) :=
  ScOperator.id _ + ScOperator.comp ⟨fun m => -ContinuousLinearMap.id ℝ _, fun m x => by simp⟩ ((F.ext {c₀} (singleton_nonempty _)).comp (F.res {c₀} (singleton_nonempty _)))

theorem offOp_apply (ξ : (formSc N δ hB) 0) : F.offOp c₀ 0 ξ = ξ - F.ext {c₀} (singleton_nonempty _) 0 (F.res {c₀} (singleton_nonempty _) 0 ξ) := by
  rw [offOp, ScOperator.add_apply, ScOperator.comp_apply, ScOperator.comp_apply, sub_eq_add_neg]; rfl

/-- **The extension by `0` of the forms along `Y_c ⊔ Y_{c₀}`, set to `0` on `Y_{c₀}`.** -/
def cut (c : I) : ScOperator (formSc N δ (F.P _ (pairSet_nonempty c₀ c)).hC) (formSc N δ hB) := (F.offOp c₀).comp (F.ext _ (pairSet_nonempty c₀ c))

variable {F c₀}

theorem evF_offOp_zero (ξ : (formSc N δ hB) 0) {x : (NodedSurface.sigma Y).S} (hx : x.1 = c₀) : evF 0 x (F.offOp c₀ 0 ξ) = 0 := by
  refine F.evF_eq_zero (T := {c₀}) (hT := singleton_nonempty _) hx ?_
  rw [offOp_apply, map_sub, (F.part {c₀} (singleton_nonempty _)).hR.resF_extForm, sub_self]

theorem evF_offOp (ξ : (formSc N δ hB) 0) {x : (NodedSurface.sigma Y).S} (hx : x.1 ≠ c₀) : evF 0 x (F.offOp c₀ 0 ξ) = evF 0 x ξ := by
  rw [offOp_apply, map_sub, (F.part {c₀} (singleton_nonempty _)).hR.ev_extForm_off _ _ _ _ fun h => hx ((F.mem_range (hT := singleton_nonempty _) x).1 h), sub_zero]

theorem evF_cut_zero (c : I) (v) {x : (NodedSurface.sigma Y).S} (hx : x.1 = c₀) : evF 0 x (F.cut c₀ c 0 v) = 0 := by
  rw [cut, ScOperator.comp_apply]; exact evF_offOp_zero _ hx

theorem evF_cut_off {c : I} (v) {x : (NodedSurface.sigma Y).S} (hx : x.1 ≠ c) : evF 0 x (F.cut c₀ c 0 v) = 0 := by
  by_cases h : x.1 = c₀
  · exact evF_cut_zero c v h
  · rw [cut, ScOperator.comp_apply, evF_offOp _ h]
    exact (F.part _ (pairSet_nonempty c₀ c)).hR.ev_extForm_off _ _ _ _ fun h1 => ((F.mem_range (hT := pairSet_nonempty c₀ c) x).1 h1).elim hx h

theorem evF_cut {c : I} (hc : c ≠ c₀) (v) {x : (NodedSurface.sigma Y).S} (hx : x.1 = c) : evF 0 x (F.cut c₀ c 0 v) = evF 0 x (F.ext _ (pairSet_nonempty c₀ c) 0 v) := by
  rw [cut, ScOperator.comp_apply, evF_offOp _ (hx ▸ hc)]

/-! ## 3. The fibres -/

variable (K : (D.chart S).FormData) (K' : ∀ T hT, (F.X T hT).FormData) {p : (D.chart S).Sp 0}

/-- The projection to the fibre commutes with the restriction. -/
theorem res_gam (h : F.Near S p) (hp : p ∈ (D.chart S).O) (T : Set I) (hT : T.Nonempty) (ξ : (D.chart S).Fm 0) :
    F.res T hT 0 (K.model.gam p ξ) = ((K' T hT).withPr K.Pr K.isCxProj).model.gam (F.κ S T hT p) (F.res T hT 0 ξ) :=
  (F.part T hT).resF_gam K (K' T hT) h.zero (h.good T hT) rfl ((F.part T hT).isPieceAt_retr S (F.S T hT) hp h.zero (h.good T hT) (h.dom T hT)) ξ

theorem κ_mem (h : F.Near S p) (T : Set I) (hT : T.Nonempty) : F.κ S T hT p ∈ (F.X T hT).O := (F.X T hT).retr.apply_mem_retract (h.dom T hT)

theorem gam_eq {T : Set I} {hT : T.Nonempty} (h : F.Near S p) {v : (F.X T hT).Fm 0} (hv : v ∈ (K' T hT).model.fib ⟨_, κ_mem h T hT⟩) : ((K' T hT).withPr K.Pr K.isCxProj).model.gam (F.κ S T hT p) v = v :=
  (K' T hT).gam_withPr K.isCxProj ⟨_, κ_mem h T hT⟩ hv

/-- Two forms with the same restriction to `T` have projections with the same restriction to `T`. -/
theorem res_gam_congr (h : F.Near S p) (hp : p ∈ (D.chart S).O) {T : Set I} (hT : T.Nonempty) {ξ ξ' : (D.chart S).Fm 0} (he : F.res T hT 0 ξ = F.res T hT 0 ξ') (K' : ∀ T hT, (F.X T hT).FormData) : F.res T hT 0 (K.model.gam p ξ) = F.res T hT 0 (K.model.gam p ξ') := by
  rw [res_gam K K' h hp, res_gam K K' h hp, he]

/-- The projection of the extension of a form of the fibre over the part has the restriction to the part. -/
theorem res_gam_ext (h : F.Near S p) (hp : p ∈ (D.chart S).O) {T : Set I} {hT : T.Nonempty} {v : (F.X T hT).Fm 0} (hv : v ∈ (K' T hT).model.fib ⟨_, κ_mem h T hT⟩) : F.res T hT 0 (K.model.gam p (F.ext T hT 0 v)) = v :=
  (res_gam K K' h hp T hT _).trans ((congrArg _ (res_ext T hT v)).trans (gam_eq K K' h hv))

/-- **The extension `cut c` maps the fibre over the part to the fibre over `p`.** -/
theorem cut_mem (h : F.Near S p) (hp : p ∈ (D.chart S).O) {c : I} (hc : c ≠ c₀) {v : (F.X _ (pairSet_nonempty c₀ c)).Fm 0} (hv : v ∈ (K' _ (pairSet_nonempty c₀ c)).model.fib ⟨_, κ_mem h _ _⟩) :
    (F.cut c₀ c 0 v : (D.chart S).Fm 0) ∈ K.model.fib ⟨p, hp⟩ := by
  have h1 : K.model.gam p (F.cut c₀ c 0 v) = F.cut c₀ c 0 v := evF_ext fun x _ => by
    by_cases hx : x.1 = c
    · have h2 : F.res {c} (singleton_nonempty _) 0 (F.cut c₀ c 0 v) = F.res {c} (singleton_nonempty _) 0 (F.ext _ (pairSet_nonempty c₀ c) 0 v) := F.res_eq fun x hx => evF_cut hc v hx
      have h3 : evF 0 x (K.model.gam p (F.cut c₀ c 0 v)) = evF 0 x (K.model.gam p (F.ext _ (pairSet_nonempty c₀ c) 0 v)) := F.evF_eq (T := {c}) hx (res_gam_congr K h hp _ h2 K')
      refine h3.trans (Eq.trans ?_ (evF_cut hc v hx).symm)
      refine F.evF_eq (T := pairSet c₀ c) (hT := pairSet_nonempty c₀ c) (Or.inl hx) ?_
      exact (res_gam_ext K K' h hp hv).trans (res_ext _ _ v).symm
    · have h2 : F.res {x.1} (singleton_nonempty _) 0 (F.cut c₀ c 0 v) = 0 := F.res_eq_zero fun x' hx' => evF_cut_off v fun h3 => hx (hx'.symm.trans h3)
      refine (F.evF_eq_zero (T := {x.1}) (hT := singleton_nonempty _) rfl ?_).trans (evF_cut_off v hx).symm
      exact (res_gam K K' h hp _ _ _).trans ((congrArg _ h2).trans (map_zero _))
  rw [← h1]
  exact K.gam_mem' hp _

/-- A form of the fibre over `p` with the restriction `v` to `Y_c ⊔ Y_{c₀}`. -/
theorem exists_fib_res (h : F.Near S p) (hp : p ∈ (D.chart S).O) {T : Set I} {hT : T.Nonempty} {v : (F.X T hT).Fm 0} (hv : v ∈ (K' T hT).model.fib ⟨_, κ_mem h T hT⟩) : ∃ ξ ∈ K.model.fib ⟨p, hp⟩, F.res T hT 0 ξ = v :=
  ⟨_, K.gam_mem' hp _, res_gam_ext K K' h hp hv⟩

/-! ## 4. The sum of the extensions -/

open Classical in
/-- **The forms over `p` which are `0` on `Y_{c₀}` are the sums of the extensions of their restrictions.** The condition on `v_c` says that `v_c` is `0` on `Y_{c₀}`. -/
theorem eq_sum_iff {v : ∀ c : {c // c ≠ c₀}, (formSc N δ (F.P _ (pairSet_nonempty c₀ c.1)).hC) 0} (hv : ∀ c, ∃ ξ : (formSc N δ hB) 0, F.res _ (pairSet_nonempty c₀ c.1) 0 ξ = v c ∧ F.res {c₀} (singleton_nonempty _) 0 ξ = 0) (ξ : (formSc N δ hB) 0) :
    (F.res {c₀} (singleton_nonempty _) 0 ξ = 0 ∧ ∀ c : {c // c ≠ c₀}, F.res _ (pairSet_nonempty c₀ c.1) 0 ξ = v c) ↔ ξ = ∑ c : {c // c ≠ c₀}, F.cut c₀ c.1 0 (v c) := by
  have h0 : ∀ {x : (NodedSurface.sigma Y).S}, x.1 = c₀ → evF 0 x (∑ c : {c // c ≠ c₀}, F.cut c₀ c.1 0 (v c)) = 0 := fun hx => by
    rw [map_sum]; exact Finset.sum_eq_zero fun c _ => evF_cut_zero _ _ hx
  have h1 : ∀ {x : (NodedSurface.sigma Y).S} (hx : x.1 ≠ c₀), evF 0 x (∑ c : {c // c ≠ c₀}, F.cut c₀ c.1 0 (v c)) = evF 0 x (F.ext _ (pairSet_nonempty c₀ x.1) 0 (v ⟨x.1, hx⟩)) := fun {x} hx => by
    rw [map_sum, Finset.sum_eq_single ⟨x.1, hx⟩ (fun c _ hc => evF_cut_off _ fun h2 => hc (Subtype.ext h2.symm)) fun h2 => absurd (Finset.mem_univ _) h2]
    exact evF_cut hx _ rfl
  have h2 : ∀ c : {c // c ≠ c₀}, ∀ {x : (NodedSurface.sigma Y).S}, x.1 = c₀ → evF 0 x (F.ext _ (pairSet_nonempty c₀ c.1) 0 (v c)) = 0 := fun c x hx => by
    obtain ⟨ξ', a1, a2⟩ := hv c
    refine (F.evF_eq (T := pairSet c₀ c.1) (hT := pairSet_nonempty c₀ c.1) (ξ' := ξ') (Or.inr hx) ?_).trans (F.evF_eq_zero (T := {c₀}) hx a2)
    exact (res_ext _ _ _).trans a1.symm
  constructor
  · rintro ⟨a1, a2⟩
    refine evF_ext fun x _ => ?_
    by_cases hx : x.1 = c₀
    · exact (F.evF_eq_zero (T := {c₀}) hx a1).trans (h0 hx).symm
    · refine Eq.trans ?_ (h1 hx).symm
      refine F.evF_eq (T := pairSet c₀ x.1) (hT := pairSet_nonempty c₀ x.1) (Or.inl rfl) ?_
      exact (a2 ⟨x.1, hx⟩).trans (res_ext _ _ _).symm
  · rintro rfl
    refine ⟨F.res_eq_zero fun x hx => h0 hx, fun c => ?_⟩
    refine (F.res_eq (ξ' := F.ext _ (pairSet_nonempty c₀ c.1) 0 (v c)) fun x hx => ?_).trans (res_ext _ _ _)
    by_cases h3 : x.1 = c₀
    · exact (h0 h3).trans (h2 c h3).symm
    · obtain rfl : c = ⟨x.1, h3⟩ := Subtype.ext (hx.resolve_right h3).symm
      exact h1 h3

end PreChart.UnionFam

/-- **The restrictions to all unions exist.** -/
theorem exists_unionFam [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (h0 : B.top = 0) (hcyl : ∀ x, ¬ B.IsTrivialCyl x) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R), Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ ∃ P : ∀ T : Set I, T.Nonempty → D.IndexPart T, ∀ T hT, Nonempty ((P T hT).𝔮.D'.Dom hβ) := by
  obtain ⟨N, L, R, D, h1, hA, h2⟩ := exists_indexParts hB h0 hcyl hβ
  choose P hP using h2
  exact ⟨N, L, R, D, h1, hA, P, hP⟩

end SFT
