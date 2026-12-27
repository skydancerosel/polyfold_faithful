import SFT.Orientation.Homotopy

/-!
# The gluing of orientations along families

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6: the orientations of the linearized operators are compared at different points of the space of maps. The operators at two points need not
differ by a compact operator, since the domains and the frames at the ends move; they depend continuously, in the norm, on the point.

* `pos_tr_path`: in a chart of the determinant bundle the transport along compact perturbations keeps the sign.
* **`IsOrn.tr`**: if `S_p - T_p` is compact for every `p`, the transport takes orientations along `T` to orientations along `S`.
* **`IsOrn.conj_family`**: conjugation by isomorphisms `A_p`, `Γ_p` which are continuous in `p`.
* **`IsOrn.glue`**: if `S_p A_p - Γ_p T_p` is compact for every `p`, then `p ↦ glue (o p)` is an orientation along `S` for every orientation `o` along `T`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm Bundle
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

/-! ## 1. The rays of a constant sign in a chart -/

theorem coordInv_ne_zero (c : LocalDetChart E F) {s : ℝ} (hs : s ≠ 0) {S : FredholmOp E F} (hS : S ∈ c.baseSet) : c.coordInv S s ≠ 0 := fun h => hs (by rw [← c.coord_coordInv hS s, h, map_zero])

/-- The ray of `det S` with the sign of `s` in the chart `c`. -/
def posRay (c : LocalDetChart E F) {s : ℝ} (hs : s ≠ 0) {S : FredholmOp E F} (hS : S ∈ c.baseSet) : Or S := rayOfNeZero ℝ (c.coordInv S s) (coordInv_ne_zero c hs hS)

theorem pos_posRay (c : LocalDetChart E F) {s : ℝ} (hs : s ≠ 0) {S : FredholmOp E F} (hS : S ∈ c.baseSet) : Pos c s S (posRay c hs hS) :=
  (pos_ray_iff c s hS _).2 (by rw [c.coord_coordInv hS]; exact mul_self_pos.2 hs)

theorem Pos.eq_posRay {c : LocalDetChart E F} {s : ℝ} (hs : s ≠ 0) {S : FredholmOp E F} {r : Or S} (h : Pos c s S r) : r = posRay c hs h.1 := pos_unique c (mul_self_pos.2 hs) h (pos_posRay c hs h.1)

theorem isOrn_posRay {B : Type*} [TopologicalSpace B] (c : LocalDetChart E F) {s : ℝ} (hs : s ≠ 0) {f : B → FredholmOp E F} (h : ∀ b, f b ∈ c.baseSet) : IsOrn f fun b => posRay c hs (h b) := fun _ => ⟨c, s, hs, Eventually.of_forall fun b => pos_posRay c hs (h b)⟩

/-- **The transport keeps the sign in a chart.** -/
theorem pos_tr_path (c : LocalDetChart E F) {s : ℝ} (hs : s ≠ 0) {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {f : B → FredholmOp E F} (hf : Continuous f) (h : ∀ b, f b ∈ c.baseSet) (b₀ b₁ : B) (hc : ∀ b, Cpt (f b₀) (f b)) {r : Or (f b₀)} (hr : Pos c s (f b₀) r) :
    Pos c s (f b₁) (tr (hc b₁) r) := by
  have := tr_eq_of_isOrn hf (isOrn_posRay c hs h) b₀ b₁ hc
  rw [hr.eq_posRay hs, this]
  exact pos_posRay c hs (h b₁)

theorem Pos.of_eq {c : LocalDetChart E F} {s : ℝ} {T S S' : FredholmOp E F} (e : S = S') {h : Cpt T S} {h' : Cpt T S'} {r : Or T} (hp : Pos c s S (tr h r)) : Pos c s S' (tr h' r) := by subst e; exact hp

/-! ## 2. The transport along a family -/

section Family

variable {B : Type*} [TopologicalSpace B]

/-- `T_p + t (S_p - T_p)`. -/
def segOp {T S : B → FredholmOp E F} (h : ∀ p, Cpt (T p) (S p)) (q : B × I) : FredholmOp E F := ⟨(T q.1).1 + (q.2 : ℝ) • ((S q.1).1 - (T q.1).1), isFredholm_add_isCompactOperator (T q.1).2 ((show IsCompactOperator ((S q.1).1 - (T q.1).1) from h q.1).smul (q.2 : ℝ))⟩

theorem continuous_segOp {T S : B → FredholmOp E F} (hT : Continuous T) (hS : Continuous S) (h : ∀ p, Cpt (T p) (S p)) : Continuous (segOp h) := by
  have c1 : Continuous fun q : B × I => (T q.1).1 := continuous_subtype_val.comp (hT.comp continuous_fst)
  have c2 : Continuous fun q : B × I => (S q.1).1 := continuous_subtype_val.comp (hS.comp continuous_fst)
  exact Continuous.subtype_mk (c1.add ((continuous_subtype_val.comp continuous_snd).smul (c2.sub c1))) _

theorem segOp_zero {T S : B → FredholmOp E F} (h : ∀ p, Cpt (T p) (S p)) (p : B) : segOp h (p, 0) = T p := Subtype.ext (by change (T p).1 + (0 : ℝ) • _ = _; rw [zero_smul, add_zero])

theorem segOp_one {T S : B → FredholmOp E F} (h : ∀ p, Cpt (T p) (S p)) (p : B) : segOp h (p, 1) = S p := Subtype.ext (by change (T p).1 + (1 : ℝ) • ((S p).1 - (T p).1) = _; rw [one_smul, add_sub_cancel])

theorem cpt_segOp {T S : B → FredholmOp E F} (h : ∀ p, Cpt (T p) (S p)) (p : B) (t : I) : Cpt (T p) (segOp h (p, t)) := by
  have e : (segOp h (p, t)).1 - (T p).1 = (t : ℝ) • ((S p).1 - (T p).1) := add_sub_cancel_left _ _
  change IsCompactOperator ((segOp h (p, t)).1 - (T p).1)
  rw [e]; exact (show IsCompactOperator ((S p).1 - (T p).1) from h p).smul (t : ℝ)

/-- **The transport along compact perturbations takes orientations along a family to orientations along a family.** -/
theorem IsOrn.tr {T S : B → FredholmOp E F} (hT : Continuous T) (hS : Continuous S) (h : ∀ p, Cpt (T p) (S p)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn S fun p => Orientation.tr (h p) (o p) := by
  intro b₀
  have hf := continuous_segOp hT hS h
  let ω : ∀ (p : B) (t : I), Or (segOp h (p, t)) := fun p t => Orientation.tr (cpt_segOp h p t) (o p)
  let P : I → Prop := fun t => ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ IsOrn (fun p : U => segOp h (p, t)) fun p => ω p t
  -- `P` is locally constant
  have loc : ∀ t₀ : I, ∀ᶠ t in 𝓝 t₀, (P t ↔ P t₀) := fun t₀ => by
    let c := localDetChartAt (segOp h (b₀, t₀))
    have h1 : segOp h ⁻¹' c.baseSet ∈ 𝓝 (b₀, t₀) := hf.continuousAt.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds (mem_baseSet_localDetChartAt _))
    rw [nhds_prod_eq] at h1
    obtain ⟨U, hU, V₁, hV₁, hUV⟩ := mem_prod_iff.1 h1
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨V, ⟨hV, hVc⟩, hVV⟩ := (path_connected_basis t₀).mem_iff.1 hV₁
    have : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1 hVc
    have step : ∀ t ∈ V, ∀ t' ∈ V, P t → P t' := fun t ht t' ht' ⟨U₁, hU₁, hb, h2⟩ => by
      have hc : Continuous fun p : U₁ => segOp h ((p : B), t) := hf.comp (continuous_subtype_val.prodMk continuous_const)
      obtain ⟨s, hs, h3⟩ := h2.exists_pos hc c (b₀ := ⟨b₀, hb⟩) (hUV ⟨mem_of_mem_nhds hU, hVV ht⟩)
      obtain ⟨W, hW, hWo, hbW⟩ := mem_nhds_iff.1 (Filter.inter_mem hU ((hU₁.isOpenMap_subtype_val.image_mem_nhds h3)))
      refine ⟨W, hWo, hbW, fun p => ⟨c, s, hs, Eventually.of_forall fun q => ?_⟩⟩
      obtain ⟨q', hq, e⟩ := (hW q.2).2
      have h4 : Pos c s (segOp h ((q : B), t)) (ω q t) := by rw [← e]; exact hq
      have hc' : ∀ v : V, Cpt (segOp h ((q : B), ((⟨t, ht⟩ : V) : I))) (segOp h ((q : B), (v : I))) := fun v => (cpt_segOp h q t).symm.trans (cpt_segOp h q v)
      have h5 := pos_tr_path c hs (f := fun v : V => segOp h ((q : B), (v : I))) (hf.comp (continuous_const.prodMk continuous_subtype_val)) (fun v => hUV ⟨(hW q.2).1, hVV v.2⟩) ⟨t, ht⟩ ⟨t', ht'⟩ hc' h4
      have h6 := tr_trans (cpt_segOp h q t) (hc' ⟨t', ht'⟩) (cpt_segOp h q t') (o q)
      have h7 : Pos c s (segOp h ((q : B), t')) (Orientation.tr (hc' ⟨t', ht'⟩) (Orientation.tr (cpt_segOp h q t) (o q))) := h5
      rw [h6] at h7; exact h7
    filter_upwards [hV] with t ht using ⟨step t ht t₀ (mem_of_mem_nhds hV), step t₀ (mem_of_mem_nhds hV) t ht⟩
  have clopen : IsClopen {t | P t} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t₀ h1 => ?_⟩, isOpen_iff_mem_nhds.2 fun t₀ h1 => ?_⟩
    · filter_upwards [loc t₀] with t ht using fun h2 => h1 (ht.1 h2)
    · filter_upwards [loc t₀] with t ht using ht.2 h1
  have h0 : P 0 := ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun p => by
    obtain ⟨c, s, hs, h1⟩ := ho.comp (continuous_subtype_val (p := fun x => x ∈ (Set.univ : Set B))) p
    refine ⟨c, s, hs, h1.mono fun q hq => ?_⟩
    exact Pos.of_eq (h := Cpt.refl (T q)) (segOp_zero h q).symm (by rw [tr_self]; exact hq)⟩
  have h1 : P 1 := by
    have := clopen.eq_univ ⟨0, h0⟩
    exact (this ▸ Set.mem_univ (1 : I) : (1 : I) ∈ {t : I | P t})
  obtain ⟨U, hU, hb, h2⟩ := h1
  obtain ⟨c, s, hs, h3⟩ := h2 ⟨b₀, hb⟩
  refine ⟨c, s, hs, ?_⟩
  filter_upwards [hU.isOpenMap_subtype_val.image_mem_nhds h3] with p hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact Pos.of_eq (segOp_one h q) hq

/-! ## 3. Conjugation by a family -/

theorem conj_path_pos (c : LocalDetChart G H) {s : ℝ} (hs : s ≠ 0) {T : FredholmOp G H} (A : I → G ≃L[ℝ] G) (Γ : I → H ≃L[ℝ] H) (hA : Continuous fun t => (A t : G →L[ℝ] G)) (hΓ : Continuous fun t => (Γ t : H →L[ℝ] H))
    (S : I → FredholmOp G H) (hS : Continuous S) (h : ∀ t v, (S t).1 (A t v) = Γ t (T.1 v)) (hA0 : ∀ v, A 0 v = v) (hΓ0 : ∀ v, Γ 0 v = v) (hSc : ∀ t, S t ∈ c.baseSet) {r : Or T} (hr : Pos c s T r) : Pos c s (S 1) (conjOr (A 1) (Γ 1) (h 1) r) := by
  let C : Set (G →L[ℝ] H) := {L | ∃ hL : L.IsFredholm, (⟨L, hL⟩ : FredholmOp G H) ∈ c.baseSet}
  have hC : ∀ L ∈ C, L.IsFredholm := fun L hL => hL.choose
  have mem : ∀ L : C, fredholmIncl hC L ∈ c.baseSet := fun L => L.2.choose_spec
  let w : LineOrientation (DetOn C hC) := ⟨fun L => posRay c hs (mem L), (isOrn_iff (fredholmIncl hC) _).2 (isOrn_posRay c hs mem)⟩
  have key := GWMemoir.General.orientation_conj_path w (T := T.1) (fun t => (S t).1) (continuous_subtype_val.comp hS) (fun t => ⟨(S t).2, hSc t⟩) A Γ hA hΓ h ⟨T.2, hr.1⟩ hA0 hΓ0
  have k1 : posRay c hs (hSc 1) = conjOr (A 1) (Γ 1) (h 1) (posRay c hs hr.1) := key
  rw [hr.eq_posRay hs, ← k1]
  exact pos_posRay c hs (hSc 1)

theorem continuousAt_symm {X : Type*} [TopologicalSpace X] {A : X → E ≃L[ℝ] G} {x : X} (hA : ContinuousAt (fun p => (A p : E →L[ℝ] G)) x) : ContinuousAt (fun p => ((A p).symm : G →L[ℝ] E)) x := by
  have h : ContinuousAt ContinuousLinearMap.inverse (A x : E →L[ℝ] G) := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (A x)).continuousAt
  have h1 := ContinuousAt.comp (f := fun p => (A p : E →L[ℝ] G)) h hA
  refine h1.congr (Eventually.of_forall fun p => ?_)
  exact ContinuousLinearMap.inverse_equiv (A p)

theorem continuous_conjOp_family {T : B → FredholmOp E F} (hT : Continuous T) {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : Continuous fun p => (A p : E →L[ℝ] G)) (hΓ : Continuous fun p => (Γ p : F →L[ℝ] H)) : Continuous fun p => conjOp (A p) (Γ p) (T p) :=
  Continuous.subtype_mk (hΓ.clm_comp ((continuous_subtype_val.comp hT).clm_comp (continuous_iff_continuousAt.2 fun _ => continuousAt_symm hA.continuousAt))) _

theorem conjOr_conjOr_congr {E₂ F₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace E₂] [CompleteSpace F₂] {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {A' : G ≃L[ℝ] E₂} {Γ' : H ≃L[ℝ] F₂} {A'' : E ≃L[ℝ] E₂} {Γ'' : F ≃L[ℝ] F₂}
    {T : FredholmOp E F} {T' : FredholmOp G H} {T'' : FredholmOp E₂ F₂} (h : ∀ v, T'.1 (A v) = Γ (T.1 v)) (h' : ∀ v, T''.1 (A' v) = Γ' (T'.1 v)) (h'' : ∀ v, T''.1 (A'' v) = Γ'' (T.1 v)) (hA : ∀ v, A' (A v) = A'' v) (hΓ : ∀ v, Γ' (Γ v) = Γ'' v) (r : Or T) :
    conjOr A' Γ' h' (conjOr A Γ h r) = conjOr A'' Γ'' h'' r := by
  have h3 : ∀ v, T''.1 ((A.trans A') v) = (Γ.trans Γ') (T.1 v) := fun v => (h' (A v)).trans (congrArg Γ' (h v))
  exact (conjOr_conjOr A Γ h A' Γ' h' h3 r).trans (conjOr_congr hA hΓ h3 h'' r)

/-- The sign in a chart is kept along a path of conjugations. -/
theorem pos_conj_segment (c : LocalDetChart G H) {s : ℝ} (hs : s ≠ 0) {T : FredholmOp E F} (a : I → E ≃L[ℝ] G) (g : I → F ≃L[ℝ] H) (ca : Continuous fun t => (a t : E →L[ℝ] G)) (cg : Continuous fun t => (g t : F →L[ℝ] H)) (hm : ∀ t, conjOp (a t) (g t) T ∈ c.baseSet)
    {r : Or T} (hp : Pos c s (conjOp (a 0) (g 0) T) (conjOr (a 0) (g 0) (conjOp_spec _ _ T) r)) : Pos c s (conjOp (a 1) (g 1) T) (conjOr (a 1) (g 1) (conjOp_spec _ _ T) r) := by
  have cA' : Continuous fun t => ((a 0).symm.trans (a t) : G →L[ℝ] G) := ca.clm_comp (continuous_const (y := ((a 0).symm : G →L[ℝ] E)))
  have cΓ' : Continuous fun t => ((g 0).symm.trans (g t) : H →L[ℝ] H) := cg.clm_comp (continuous_const (y := ((g 0).symm : H →L[ℝ] F)))
  have hcj : ∀ t v, (conjOp (a t) (g t) T).1 ((a 0).symm.trans (a t) v) = (g 0).symm.trans (g t) ((conjOp (a 0) (g 0) T).1 v) := fun t v => by
    have e1 := conjOp_spec (a t) (g t) T ((a 0).symm v)
    have e2 := conjOp_spec (a 0) (g 0) T ((a 0).symm v)
    rw [(a 0).apply_symm_apply] at e2
    change (conjOp (a t) (g t) T).1 (a t ((a 0).symm v)) = g t ((g 0).symm ((conjOp (a 0) (g 0) T).1 v))
    rw [e1, e2, (g 0).symm_apply_apply]
  have cS : Continuous fun t => conjOp (a t) (g t) T := Continuous.subtype_mk (cg.clm_comp ((continuous_const (y := T.1)).clm_comp (continuous_iff_continuousAt.2 fun _ => continuousAt_symm ca.continuousAt))) _
  have key := conj_path_pos c hs (fun t => (a 0).symm.trans (a t)) (fun t => (g 0).symm.trans (g t)) cA' cΓ' (fun t => conjOp (a t) (g t) T) cS hcj (fun v => (a 0).apply_symm_apply v) (fun v => (g 0).apply_symm_apply v) hm hp
  have e := conjOr_conjOr_congr (conjOp_spec (a 0) (g 0) T) (hcj 1) (conjOp_spec (a 1) (g 1) T) (fun v => congrArg (a 1) ((a 0).symm_apply_apply v)) (fun v => congrArg (g 1) ((g 0).symm_apply_apply v)) r
  exact e ▸ key

theorem seg_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V) : x + ((0 : I) : ℝ) • y = x := by change x + (0 : ℝ) • y = x; rw [zero_smul, add_zero]

theorem seg_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V) : x + ((1 : I) : ℝ) • (y - x) = y := by change x + (1 : ℝ) • (y - x) = y; rw [one_smul, add_sub_cancel]

/-- The segments from `A₀`, `Γ₀` stay in a chart. -/
theorem exists_segment (c : LocalDetChart G H) {T₀ : FredholmOp E F} {A₀ : E ≃L[ℝ] G} {Γ₀ : F ≃L[ℝ] H} (h₀ : conjOp A₀ Γ₀ T₀ ∈ c.baseSet) :
    ∃ ε > 0, ∀ (T : FredholmOp E F) (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H), ‖T.1 - T₀.1‖ < ε → ‖(A : E →L[ℝ] G) - A₀‖ < ε → ‖(Γ : F →L[ℝ] H) - Γ₀‖ < ε → ∃ (a : I → E ≃L[ℝ] G) (g : I → F ≃L[ℝ] H), (Continuous fun t => (a t : E →L[ℝ] G)) ∧ (Continuous fun t => (g t : F →L[ℝ] H)) ∧
      a 0 = A₀ ∧ g 0 = Γ₀ ∧ a 1 = A ∧ g 1 = Γ ∧ ∀ t, conjOp (a t) (g t) T ∈ c.baseSet := by
  let Φ : (E →L[ℝ] G) × (F →L[ℝ] H) × (E →L[ℝ] F) → (G →L[ℝ] H) := fun q => q.2.1 ∘L q.2.2 ∘L ContinuousLinearMap.inverse q.1
  have hΦ : ContinuousAt Φ ((A₀ : E →L[ℝ] G), (Γ₀ : F →L[ℝ] H), T₀.1) := by
    have h1 : ContinuousAt (fun q : (E →L[ℝ] G) × (F →L[ℝ] H) × (E →L[ℝ] F) => ContinuousLinearMap.inverse q.1) ((A₀ : E →L[ℝ] G), (Γ₀ : F →L[ℝ] H), T₀.1) :=
      ContinuousAt.comp (f := fun q : (E →L[ℝ] G) × (F →L[ℝ] H) × (E →L[ℝ] F) => q.1) (g := ContinuousLinearMap.inverse) (x := ((A₀ : E →L[ℝ] G), (Γ₀ : F →L[ℝ] H), T₀.1)) (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) A₀).continuousAt continuousAt_fst
    exact (continuous_fst.comp continuous_snd).continuousAt.clm_comp ((continuous_snd.comp continuous_snd).continuousAt.clm_comp h1)
  have hb : {L : G →L[ℝ] H | ‖L - c.T‖ < c.ε} ∈ 𝓝 (Φ ((A₀ : E →L[ℝ] G), (Γ₀ : F →L[ℝ] H), T₀.1)) := by
    refine (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds ?_
    change ‖(Γ₀ : F →L[ℝ] H) ∘L T₀.1 ∘L ContinuousLinearMap.inverse (A₀ : E →L[ℝ] G) - c.T‖ < c.ε
    rw [ContinuousLinearMap.inverse_equiv]; exact h₀
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.mem_nhds_iff.1 (hΦ.preimage_mem_nhds hb)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1 A₀.nhds
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.mem_nhds_iff.1 Γ₀.nhds
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun T A Γ hT hA hΓ => ?_⟩
  have sA : ∀ t : I, ‖(A₀ : E →L[ℝ] G) + (t : ℝ) • ((A : E →L[ℝ] G) - A₀) - A₀‖ < min ε₁ (min ε₂ ε₃) := fun t => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]; exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hA
  have sΓ : ∀ t : I, ‖(Γ₀ : F →L[ℝ] H) + (t : ℝ) • ((Γ : F →L[ℝ] H) - Γ₀) - Γ₀‖ < min ε₁ (min ε₂ ε₃) := fun t => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]; exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hΓ
  choose a ha using fun t => h2 (mem_ball_iff_norm.2 ((sA t).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  choose g hg using fun t => h3 (mem_ball_iff_norm.2 ((sΓ t).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have ca : (fun t => (a t : E →L[ℝ] G)) = fun t : I => (A₀ : E →L[ℝ] G) + (t : ℝ) • ((A : E →L[ℝ] G) - A₀) := funext ha
  have cg : (fun t => (g t : F →L[ℝ] H)) = fun t : I => (Γ₀ : F →L[ℝ] H) + (t : ℝ) • ((Γ : F →L[ℝ] H) - Γ₀) := funext hg
  have q1 : Continuous fun t => (a t : E →L[ℝ] G) := by rw [ca]; exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have q2 : Continuous fun t => (g t : F →L[ℝ] H) := by rw [cg]; exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have q3 : a 0 = A₀ := ContinuousLinearEquiv.coe_injective ((ha 0).trans (seg_zero _ _))
  have q4 : g 0 = Γ₀ := ContinuousLinearEquiv.coe_injective ((hg 0).trans (seg_zero _ _))
  have q5 : a 1 = A := ContinuousLinearEquiv.coe_injective ((ha 1).trans (seg_one _ _))
  have q6 : g 1 = Γ := ContinuousLinearEquiv.coe_injective ((hg 1).trans (seg_one _ _))
  refine ⟨a, g, q1, q2, q3, q4, q5, q6, fun t => ?_⟩
  · have h4 : ((a t : E →L[ℝ] G), (g t : F →L[ℝ] H), T.1) ∈ Metric.ball ((A₀ : E →L[ℝ] G), (Γ₀ : F →L[ℝ] H), T₀.1) ε₁ := by
      rw [mem_ball_iff_norm]
      refine max_lt ?_ (max_lt ?_ ?_)
      · change ‖(a t : E →L[ℝ] G) - A₀‖ < ε₁; rw [ha]; exact (sA t).trans_le (min_le_left _ _)
      · change ‖(g t : F →L[ℝ] H) - Γ₀‖ < ε₁; rw [hg]; exact (sΓ t).trans_le (min_le_left _ _)
      · exact hT.trans_le (min_le_left _ _)
    have h5 : ‖Φ ((a t : E →L[ℝ] G), (g t : F →L[ℝ] H), T.1) - c.T‖ < c.ε := h1 h4
    have h6 : Φ ((a t : E →L[ℝ] G), (g t : F →L[ℝ] H), T.1) = (conjOp (a t) (g t) T).1 := congrArg (fun L => (g t : F →L[ℝ] H) ∘L T.1 ∘L L) (ContinuousLinearMap.inverse_equiv (a t))
    rw [h6] at h5
    exact h5

/-- **Conjugation by isomorphisms which are continuous in the parameter** takes orientations along a family to orientations along a family. -/
theorem IsOrn.conj_family {T : B → FredholmOp E F} (hT : Continuous T) {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : Continuous fun p => (A p : E →L[ℝ] G)) (hΓ : Continuous fun p => (Γ p : F →L[ℝ] H)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) :
    IsOrn (fun p => conjOp (A p) (Γ p) (T p)) fun p => conjOr (A p) (Γ p) (conjOp_spec (A p) (Γ p) (T p)) (o p) := by
  intro b₀
  have hc₀ : Continuous fun p => conjOp (A b₀) (Γ b₀) (T p) := (continuous_conjOp' (A b₀) (Γ b₀)).comp hT
  have h1 : IsOrn (fun p => conjOp (A b₀) (Γ b₀) (T p)) fun p => conjOr (A b₀) (Γ b₀) (conjOp_spec _ _ (T p)) (o p) := IsOrn.conj hT hc₀ (A b₀) (Γ b₀) (fun p => conjOp_spec _ _ (T p)) ho
  let c := localDetChartAt (conjOp (A b₀) (Γ b₀) (T b₀))
  have hb : conjOp (A b₀) (Γ b₀) (T b₀) ∈ c.baseSet := mem_baseSet_localDetChartAt _
  obtain ⟨s, hs, h2⟩ := h1.exists_pos hc₀ c hb
  obtain ⟨ε, hε, h3⟩ := exists_segment c hb
  have n1 : ∀ᶠ p in 𝓝 b₀, ‖(T p).1 - (T b₀).1‖ < ε := by
    have := (continuous_subtype_val.comp hT).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (T b₀).1 hε)
    filter_upwards [this] with p hp using mem_ball_iff_norm.1 hp
  have n2 : ∀ᶠ p in 𝓝 b₀, ‖(A p : E →L[ℝ] G) - A b₀‖ < ε := by
    filter_upwards [hA.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with p hp using mem_ball_iff_norm.1 hp
  have n3 : ∀ᶠ p in 𝓝 b₀, ‖(Γ p : F →L[ℝ] H) - Γ b₀‖ < ε := by
    filter_upwards [hΓ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with p hp using mem_ball_iff_norm.1 hp
  refine ⟨c, s, hs, ?_⟩
  filter_upwards [h2, n1, n2, n3] with p hp m1 m2 m3
  obtain ⟨a, g, ca, cg, a0, g0, a1, g1, hm⟩ := h3 (T p) (A p) (Γ p) m1 m2 m3
  have key := pos_conj_segment c hs a g ca cg hm (r := o p) (by rw [a0, g0]; exact hp)
  rw [a1, g1] at key
  exact key

/-- **Gluing along a family.** If `S_p A_p - Γ_p T_p` is compact for every `p` and everything is continuous in `p`, the gluing map takes orientations along `T` to orientations along `S`. -/
theorem IsOrn.glue {T : B → FredholmOp E F} {S : B → FredholmOp G H} (hT : Continuous T) (hS : Continuous S) {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : Continuous fun p => (A p : E →L[ℝ] G)) (hΓ : Continuous fun p => (Γ p : F →L[ℝ] H))
    (h : ∀ p, Near (A p) (Γ p) (T p) (S p)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn S fun p => Orientation.glue (h p) (o p) :=
  IsOrn.tr (continuous_conjOp_family hT hA hΓ) hS h (IsOrn.conj_family hT hA hΓ ho)

end Family

end SFT.Orientation
