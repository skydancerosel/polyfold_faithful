import SFT.Orientation.NeckStabValue
import SFT.Orientation.StabSplit
import SFT.Orientation.StabStrong

/-!
# The orientation of a surface with long necks, read by a stabilization on that surface

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5, and *Polyfold and Fredholm Theory* (Springer 2021), §6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`T_R = T + ∑_n e'_n N_n(R_n) r_n` is the operator with the necks of the model, `(A, Γ)` are total gluing maps to `S ⊕ S₀`, `S₀` an isomorphism, such that `Γ⁻¹ (S ⊕ S₀) A` is near `T_R`. A stabilization `(c', π')` of `S` is compared with a stabilization `(c, π)` of `T`.

* `tendsto_surfOp_apply`: `T_R x → T x` for each `x`, if the necks become long.
* **`ends_read_glue`**: if `Γ⁻¹(c', 0) → c` and `π' pr₁ A → π` at each vector, then for long necks `(c', π')` stabilizes `S`, and the orientation of `S` given by the gluing maps has the reading by `(c', π')` which the orientation of `T` has by `(c, π)`.
* `exists_tr_totGlueOr`: the orientations for two operators `S`, `S'` with `S' - S` compact.
* **`FillData.read_conj_orn`**, **`FillData.conj_orn_move`**: the same for the orientation given by a filled operator: if the forms of `(c, π)` lie in the image of the projection of the fibres, and the conditions see only the image of `Dr`, then `(c, π)` gives a stabilization of the operator on the glued surface, with the same reading. An orientation with this reading is the one given by the filled operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

section Glue

variable {E F G H G₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]

/-- If the gluing maps take `T` to `S ⊕ S₀` up to a compact operator, and `S' - S` is compact, then they take `T` to `S' ⊕ S₀`, and the orientation of `S'` is the transport of the one of `S`. -/
theorem exists_tr_totGlueOr {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {T : FredholmOp E F} {S S' : FredholmOp G H} {S₀ : FredholmOp G₀ H₀} (h₀ : IsIso S₀) (n : Near A Γ T (prodOp S S₀)) (k : Cpt S S') :
    ∃ n' : Near A Γ T (prodOp S' S₀), ∀ o, totGlueOr n' h₀ o = tr k (totGlueOr n h₀ o) := by
  have k₀ := Cpt.refl S₀
  have n' : Near A Γ T (prodOp S' S₀) := Cpt.trans n (k.sum k₀)
  refine ⟨n', fun o => totGlueOr_eq_of n' h₀ ?_⟩
  have e1 := tr_sum k k₀ (k.sum k₀) (totGlueOr n h₀ o) (unitOr h₀)
  rw [tr_self, sumRay_totGlueOr] at e1
  rw [← e1]
  exact tr_trans _ _ _ _

/-! ## 1. The orientation given by a filled operator -/

variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **The orientation given by a filled operator, read on the glued surface.** `(a, g)` are the coordinates of `p E` and `q F` in which `Tf` is the operator `Q` on the glued surface. The forms `c x` lie in `q F`, and `π v` depends only on `p v`. Then the stabilization `(g c, π a⁻¹)` of `Q` reads the orientation as `(c, π)` reads `o`. -/
theorem FillData.read_conj_orn {L : E →L[ℝ] F} (d : FillData L) (hL : L.IsFredholm) {a : rangeS d.p ≃L[ℝ] G} {g : rangeS d.q ≃L[ℝ] H} {Q : FredholmOp G H} (e : ∀ v, Q.1 (a v) = g ((d.resOp hL).1 v)) {𝒮 : Stab E F C K} {𝒮' : Stab G H C K}
    (hq : ∀ x, d.q (𝒮.c x) = 𝒮.c x) (hc : ∀ x (y : rangeS d.q), (y : F) = 𝒮.c x → 𝒮'.c x = g y) (hπ : ∀ v, 𝒮.π v = 𝒮'.π (a (d.totA v).1)) (h : 𝒮.Good ⟨L, hL⟩) :
    ∃ h' : 𝒮'.Good Q, ∀ o, Stab.read h' (conjOr a g e (d.orn hL o)) = Stab.read h o := by
  have s : Stab.Compat d.totA d.totG 𝒮 (𝒮'.pull a g) := ⟨fun x => by
    have h1 : (split d.q d.idem_q (𝒮.c x)).2 = 0 := Subtype.ext (by change 𝒮.c x - d.q (𝒮.c x) = 0; rw [hq, sub_self])
    have h2 : d.totG (𝒮.c x) = ((split d.q d.idem_q (𝒮.c x)).1, 0) := by
      change ((split d.q d.idem_q (𝒮.c x)).1 - d.shearMap (split d.q d.idem_q (𝒮.c x)).2, (split d.q d.idem_q (𝒮.c x)).2) = _
      rw [h1, map_zero, sub_zero]
    rw [h2]
    refine Prod.ext ?_ rfl
    change _ = g.symm (𝒮'.c x)
    rw [hc x (split d.q d.idem_q (𝒮.c x)).1 (hq x), ContinuousLinearEquiv.symm_apply_apply], hπ⟩
  have g₁ := (Stab.good_split s (d.tot_intertwines hL) d.isIso_isoOp).1 h
  have h' : 𝒮'.Good Q := (Stab.pull_good_iff e).1 g₁
  exact ⟨h', fun o => (Stab.read_pull e g₁ h' _).trans (Stab.read_totGlueOr s (d.tot_intertwines hL) d.isIso_isoOp h g₁ o)⟩

/-- **The orientation given by a filled operator is determined by its reading**: `T` is the operator at the building, `(c, π)` is good at `T` and at the filled operator `L` at a point near it. An orientation `o'` of `Q` which has by `(g c, π a⁻¹)` the reading of `o` is the one given by `o`. -/
theorem FillData.conj_orn_move {T : FredholmOp E F} {L : E →L[ℝ] F} (d : FillData L) (hL : L.IsFredholm) {a : rangeS d.p ≃L[ℝ] G} {g : rangeS d.q ≃L[ℝ] H} {Q : FredholmOp G H} (e : ∀ v, Q.1 (a v) = g ((d.resOp hL).1 v)) {𝒮 : Stab E F C K} {𝒮' : Stab G H C K}
    (hq : ∀ x, d.q (𝒮.c x) = 𝒮.c x) (hc : ∀ x (y : rangeS d.q), (y : F) = 𝒮.c x → 𝒮'.c x = g y) (hπ : ∀ v, 𝒮.π v = 𝒮'.π (a (d.totA v).1)) (h₀ : 𝒮.Good T) (h : 𝒮.Good ⟨L, hL⟩)
    {o : Or T} {o' : Or Q} (h' : 𝒮'.Good Q) (hr : Stab.read h' o' = Stab.read h₀ o) : conjOr a g e (d.orn hL (Stab.move h₀ h o)) = o' := by
  obtain ⟨h'', H⟩ := d.read_conj_orn hL e hq hc hπ h
  exact (Stab.read_bijective h').1 ((H _).trans ((Stab.read_move h₀ h o).trans hr.symm))

end Glue

/-! ## 2. Long necks -/

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n} (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))
  {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0))

include hD in
/-- **The operators with the necks converge to `T` at each vector**, if all necks become long. -/
theorem tendsto_surfOp_apply (T : FredholmOp E F) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (x : E) : Tendsto (fun i => (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1 x) l (𝓝 (T.1 x)) := by
  have h1 : ∀ n, Tendsto (fun ρ => N n ρ (r n x)) atTop (𝓝 0) := fun n => by
    obtain ⟨M, hM0, hM⟩ := (hD n).bound
    refine squeeze_zero_norm' (a := fun ρ => M * ‖ψ n ρ (r n x)‖) ?_ (by simpa using ((hD n).tendsto (r n x)).norm.const_mul M)
    filter_upwards [eventually_ge_atTop 4] with ρ hρ
    rw [← (hD n).right]
    exact (N n ρ).le_of_opNorm_le (hM ρ hρ).1 _
  have h2 : Tendsto (fun i => ∑ n, e' n (N n (R i n) (r n x))) l (𝓝 (∑ n : 𝒩, e' n 0)) := tendsto_finsetSum _ fun n _ => ((e' n).continuous.tendsto 0).comp ((h1 n).comp (hR n))
  have h3 := h2.const_add (T.1 x)
  simp only [map_zero, Finset.sum_const_zero, add_zero] at h3
  exact h3.congr fun i => congrArg (T.1 x + ·) (surfK_apply e' N r (R i) x).symm

include hD in
/-- The operators with the necks are bounded. -/
theorem eventually_norm_surfOp_le (T : FredholmOp E F) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) : ∃ M : ℝ, ∀ᶠ i in l, ‖(surfOp T (fun n => (hD n).isCompact) e' r (R i)).1‖ ≤ M := by
  choose M hM0 hM using fun n => (hD n).bound
  refine ⟨‖T.1‖ + ∑ n, ‖e' n‖ * (M n * ‖r n‖), ?_⟩
  filter_upwards [eventually_all.2 fun n => (hR n).eventually_ge_atTop 4] with i h4
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM n _ (h4 n)).1 (norm_nonneg _))) (norm_nonneg _))

include hD hψ in
/-- **Two stabilizations which are near at each vector, near the operator with the necks.** `P_i` is near `T_{R_i}`, and `(c_i, π_i) → (c, π)` at each vector. For long necks `(c_i, π_i)` stabilizes `P_i`, and the reading of the transport of `o` by `(c_i, π_i)` is the reading of `o` by `(c, π)`. -/
theorem ends_read_near (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T)
    {P : ι → FredholmOp E F} (k : ∀ i, Cpt T (P i)) (hP : Tendsto (fun i => ‖(P i).1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1‖) l (𝓝 0))
    {𝒮' : ι → Stab E F A₀ B₀} (hc : ∀ x, Tendsto (fun i => (𝒮' i).c x) l (𝓝 (𝒮.c x))) (hπ : ∀ v, Tendsto (fun i => (𝒮' i).π v) l (𝓝 (𝒮.π v))) {M' : ℝ} (hM' : ∀ᶠ i in l, ‖(𝒮' i).π‖ ≤ M') :
    ∀ᶠ i in l, ∃ h' : (𝒮' i).Good (P i), ∀ o, Stab.read h' (tr (k i) o) = Stab.read h𝒮 o := by
  obtain ⟨ρ, hρ, H⟩ := ends_near_transport hD hψ T hE hR 𝒮 h𝒮
  choose M hM0 hM using fun n => (hD n).modelChange
  obtain ⟨ρ', hρ', H'⟩ := ends_bijective hD hψ T hE hR 𝒮 h𝒮 (∑ n, M n)
  have hb : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - (P i).1‖ < ρ' / 2 → Function.Bijective (𝒮.opL S) := by
    filter_upwards [H', eventually_all.2 fun n => (hR n).eventually_ge_atTop 4, hP.eventually_lt_const (half_pos hρ')] with i h1 h4 h2 S hS
    refine h1 (fun n => N n (R i n) ∘L ContinuousLinearMap.fst ℝ (X n) (W n)) (fun n => (hM n _ (h4 n)).mono (Finset.single_le_sum (fun m _ => hM0 m) (Finset.mem_univ n))) S ?_
    have := norm_add_le (S - (P i).1) ((P i).1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (by linarith)
  obtain ⟨M₁, hM₁⟩ := eventually_norm_surfOp_le (e' := e') (r := r) hD T hR
  have hn : ∀ᶠ i in l, ‖(P i).1‖ ≤ 1 + M₁ := by
    filter_upwards [hM₁, hP.eventually_lt_const one_pos] with i h1 h2
    have := norm_add_le ((P i).1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1) (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1
    rw [sub_add_cancel] at this
    linarith
  have hs : ∀ x, Tendsto (fun i => (P i).1 x) l (𝓝 (T.1 x)) := fun x => by
    have h1 : Tendsto (fun i => ((P i).1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1) x) l (𝓝 0) :=
      squeeze_zero_norm (fun i => ((P i).1 - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1).le_opNorm x) (by simpa using hP.mul_const ‖x‖)
    have h2 := h1.add (tendsto_surfOp_apply (e' := e') (r := r) hD T hR x)
    rw [zero_add] at h2
    exact h2.congr fun i => sub_add_cancel ((P i).1 x) _
  filter_upwards [Stab.eventually_read_strong h𝒮 (half_pos hρ') hn hb hs hc hπ hM', H, hP.eventually_lt_const hρ] with i h1 h2 h3
  obtain ⟨g₀, g₁, h4⟩ := h1 (P i).2
  obtain ⟨g, h5⟩ := h2 (P i) (k i) h3
  exact ⟨g₁, fun o => (h4 _).trans ((congrArg (Stab.read g₀) (h5 o)).symm.trans (Stab.read_move h𝒮 g o))⟩

include hD hψ in
/-- **The orientation given by gluing maps, read on the glued surface.** The gluing maps `(A_i, Γ_i)` take operators near `T_{R_i}` to `S_i ⊕ S₀`, `S₀` an isomorphism. `(c'_i, π'_i)` are stabilizations for `S_i`, and `Γ_i⁻¹ (c'_i, 0) → c`, `π'_i pr₁ A_i → π` at each vector. For long necks `(c'_i, π'_i)` stabilizes `S_i`, and the glued orientation has the reading of `o`. This determines it. -/
theorem ends_read_glue (T : FredholmOp E F) (hE : SurfaceEnds T.1 D ψ e e' r) {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T)
    {G H' G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H' i)] [∀ i, NormedSpace ℝ (H' i)] [∀ i, CompleteSpace (H' i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)]
    {A : ∀ i, E ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, F ≃L[ℝ] (H' i × H₀ i)} {S : ∀ i, FredholmOp (G i) (H' i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i)) (hn : ∀ i, Near (A i) (Γ i) T (prodOp (S i) (S₀ i)))
    (hP : Tendsto (fun i => ‖((Γ i).symm : (H' i × H₀ i) →L[ℝ] F) ∘L (prodOp (S i) (S₀ i)).1 ∘L (A i : E →L[ℝ] (G i × G₀ i)) - (surfOp T (fun n => (hD n).isCompact) e' r (R i)).1‖) l (𝓝 0))
    {𝒮' : ∀ i, Stab (G i) (H' i) A₀ B₀} (hc : ∀ x, Tendsto (fun i => (Γ i).symm ((𝒮' i).c x, 0)) l (𝓝 (𝒮.c x))) (hπ : ∀ v, Tendsto (fun i => (𝒮' i).π (A i v).1) l (𝓝 (𝒮.π v))) {M' : ℝ} (hM' : ∀ᶠ i in l, ∀ v, ‖(𝒮' i).π (A i v).1‖ ≤ M' * ‖v‖) :
    ∀ᶠ i in l, ∃ h' : (𝒮' i).Good (S i), ∀ o, Stab.read h' (totGlueOr (hn i) (h₀ i) o) = Stab.read h𝒮 o := by
  let P : ι → FredholmOp E F := fun i => conjOp (A i).symm (Γ i).symm (prodOp (S i) (S₀ i))
  have hA : ∀ i v, (prodOp (S i) (S₀ i)).1 (A i v) = Γ i ((P i).1 v) := fun i v => by
    have := conjOp_spec (A i).symm (Γ i).symm (prodOp (S i) (S₀ i)) (A i v)
    rw [ContinuousLinearEquiv.symm_apply_apply] at this
    exact (Γ i).symm_apply_eq.1 this.symm
  have k : ∀ i, Cpt T (P i) := fun i => by
    have c1 : IsCompactOperator ((prodOp (S i) (S₀ i)).1 - (conjOp (A i) (Γ i) T).1) := hn i
    refine cast (congrArg IsCompactOperator (funext fun v => ?_)) ((c1.comp_clm (A i : E →L[ℝ] G i × G₀ i)).clm_comp ((Γ i).symm : H' i × H₀ i →L[ℝ] F))
    change (Γ i).symm ((prodOp (S i) (S₀ i)).1 (A i v) - (conjOp (A i) (Γ i) T).1 (A i v)) = (P i).1 v - T.1 v
    rw [hA, conjOp_spec, ← map_sub, ContinuousLinearEquiv.symm_apply_apply]
  let 𝒮₁ : ι → Stab E F A₀ B₀ := fun i => ⟨((Γ i).symm : (H' i × H₀ i) →L[ℝ] F) ∘L ContinuousLinearMap.inl ℝ (H' i) (H₀ i) ∘L (𝒮' i).c, (𝒮' i).π ∘L ContinuousLinearMap.fst ℝ (G i) (G₀ i) ∘L (A i : E →L[ℝ] (G i × G₀ i))⟩
  have s : ∀ i, Stab.Compat (A i) (Γ i) (𝒮₁ i) (𝒮' i) := fun i => ⟨fun x => (Γ i).apply_symm_apply _, fun v => rfl⟩
  have hb : ∀ᶠ i in l, ‖(𝒮₁ i).π‖ ≤ max M' 0 := by
    filter_upwards [hM'] with i h
    exact ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => (h v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  filter_upwards [ends_read_near hD hψ T hE hR 𝒮 h𝒮 k hP (𝒮' := 𝒮₁) hc hπ hb] with i ⟨g, hg⟩
  refine ⟨(Stab.good_split (s i) (hA i) (h₀ i)).1 g, fun o => ?_⟩
  have e1 : totGlueOr (hn i) (h₀ i) o = totGlueOr (near_of_eq (hA i)) (h₀ i) (tr (k i) o) := totGlueOr_eq_of _ _ (by
    rw [sumRay_totGlueOr, glue_eq_conjOr _ (hA i)]
    exact (tr_conj (A i) (Γ i) (conjOp_spec _ _ _) (hA i) (k i) (hn i) o).symm)
  rw [e1, Stab.read_totGlueOr (s i) (hA i) (h₀ i) g]
  exact hg o

end SFT.Orientation
