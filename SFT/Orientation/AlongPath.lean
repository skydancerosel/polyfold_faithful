import SFT.Orientation.PathShift

/-!
# The path of operators near a building

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Two paths of Fredholm operators with the same ends can give transports of the orientations which differ by a sign. So the path from the operator with the necks of the models to an operator `S₁` near `(1 + ∑ Q_n)(T + ∑ A_n)` is given here by a formula, in which no stabilization occurs.

* `fillPath`: the path. **`fillPath_sub`**: the paths for `(T, S₁)` and for `(T - K, S₁ - κ)` differ by the compact operators `(1 - t) K + t κ`.
* `alongOr_tr`: the transports along two paths which differ by compact operators.
* `GoodAlong T P 𝒮`: the transport along `P` is the one through the operators stabilized by `𝒮`. `GoodAlong.move_eq`: it is then the same for all such `𝒮`. `GoodAlong.map_ofFill`, `GoodAlong.exists_pathNear`: the gluing map along `P` with the total gluing maps of a filler.
* **`FillNecks.eventually_goodAlong`**, **`FillNecks.eventually_goodAlong_sub`**: for every `𝒮` which is good at `T` (at `T - K`) this holds finally along `fillPath`, for operators near `(1 + ∑ Q_n)(T + ∑ A_n)`, and after subtraction of collectively compact operators `κ_i` which converge to `K` at each vector.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

open Polyfold SFT.Fredholm

/-! ## 1. The transport along a given path -/

section Along

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  {A₁ B₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]

/-- A continuous path of operators which are Fredholm for `0 ≤ t ≤ 1`. -/
def toPath (S : ℝ → E →L[ℝ] F) (hS : Continuous S) (hF : ∀ t : I, (S t).IsFredholm) : C(I, FredholmOp E F) := ⟨fun t => ⟨S t, hF t⟩, (hS.comp continuous_subtype_val).subtype_mk _⟩

/-- **The transports along two paths which differ by compact operators** correspond to each other by the transport along compact perturbations at the two ends. -/
theorem alongOr_tr {P P' : C(I, FredholmOp E F)} (hc : ∀ t, Cpt (P t) (P' t)) (r : Or (P 0)) : alongOr P' (tr (hc 0) r) = tr (hc 1) (alongOr P r) := by
  obtain ⟨o, ho, rfl⟩ := exists_isOrn P 0 r
  rw [alongOr_eq P ho]
  exact alongOr_eq P' (ho.tr P.continuous P'.continuous hc)

/-- **The transport of the orientations of `T` along `P` is the one through the operators stabilized by `𝒮`**; `P 0 - T` is compact and `𝒮` is good at `P 1`. -/
def GoodAlong (T : FredholmOp E F) (P : C(I, FredholmOp E F)) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T) : Prop :=
  ∃ (κ : Cpt T (P 0)) (h' : 𝒮.Good (P 1)), ∀ o : Or T, alongOr P (tr κ o) = Stab.move h𝒮 h' o

variable {T : FredholmOp E F} {P : C(I, FredholmOp E F)} {𝒮 : Stab E F A₀ B₀} {h𝒮 : 𝒮.Good T}

/-- **Two stabilizations with this property for one path** give the same transport. -/
theorem GoodAlong.move_eq (h : GoodAlong T P 𝒮 h𝒮) {𝒯 : Stab E F A₁ B₁} {h𝒯 : 𝒯.Good T} (k : GoodAlong T P 𝒯 h𝒯) {S : FredholmOp E F} (e : P 1 = S) (h₁ : 𝒮.Good S) (h₂ : 𝒯.Good S) (o : Or T) : Stab.move h𝒮 h₁ o = Stab.move h𝒯 h₂ o := by
  subst e
  obtain ⟨_, _, h3⟩ := h
  obtain ⟨_, _, k3⟩ := k
  exact (h3 o).symm.trans (k3 o)

/-- **The gluing map along `P`** with the total gluing maps of a filler for `P 1`. -/
theorem GoodAlong.map_ofFill (h : GoodAlong T P 𝒮 h𝒮) (κ : Cpt T (P 0)) (h' : 𝒮.Good (P 1)) (d : FillData (P 1).1) (o : Or T) :
    (PathNear.ofFill P κ d).map o = sumRay (d.orn (P 1).2 (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp) := by
  obtain ⟨_, _, h3⟩ := h
  obtain ⟨w, w1, w2⟩ := exists_isOrn P 0 (tr κ o)
  rw [PathNear.map_ofFill P κ d w1 w2, ← h3 o, ← w2, alongOr_eq P w1]

/-- **The gluing map along a path to `T₁`**, with the total gluing maps of a filler for `T₁`. The path of `M` is the given one, so `M.map` is determined by it (`PathNear.map_congr`). -/
theorem GoodAlong.exists_pathNear {S : ℝ → E →L[ℝ] F} {hS : Continuous S} {hF : ∀ t : I, (S t).IsFredholm} (h : GoodAlong T (toPath S hS hF) 𝒮 h𝒮) {T₁ : E →L[ℝ] F} (h1 : S 1 = T₁) (d : FillData T₁) :
    ∃ (hA : T₁.IsFredholm) (h' : 𝒮.Good ⟨T₁, hA⟩) (M : PathNear d.totA d.totG T (prodOp (d.resOp hA) d.isoOp)), (∀ t : I, (M.path t).1 = S t) ∧ ∀ o : Or T, M.map o = sumRay (d.orn hA (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp) := by
  subst h1
  obtain ⟨κ, h', -⟩ := id h
  exact ⟨hF 1, h', PathNear.ofFill (toPath S hS hF) κ d, fun _ => rfl, h.map_ofFill κ h' d⟩

/-- The transport through the stabilized operators along a segment of compact operators, on which the stabilization is good. -/
theorem Stab.move_eq_tr_of_segment {T₁ T₂ : FredholmOp E F} (k : Cpt T₁ T₂) {C : E →L[ℝ] F} (hC : T₂.1 = T₁.1 - C) (h₁ : 𝒮.Good T₁) (h₂ : 𝒮.Good T₂) (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (𝒮.opL (T₁.1 - t • C))) (o : Or T₁) : Stab.move h₁ h₂ o = tr k o := by
  let S : I → FredholmOp E F := fun t => ⟨T₁.1 - (t : ℝ) • C, Stab.isFredholm_of_bijective (hb t t.2)⟩
  have hS : Continuous S := Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.smul continuous_const)) _
  have s0 : S 0 = T₁ := Subtype.ext (by change T₁.1 - (0 : ℝ) • C = _; rw [zero_smul, sub_zero])
  have s1 : S 1 = T₂ := Subtype.ext (by change T₁.1 - (1 : ℝ) • C = _; rw [one_smul, hC])
  have cC : IsCompactOperator C := by
    have h1 : IsCompactOperator (T₂.1 - T₁.1) := k
    have e : T₂.1 - T₁.1 = -C := by rw [hC]; abel
    rw [e] at h1
    have h2 : IsCompactOperator (-(-C)) := h1.neg
    rwa [neg_neg] at h2
  have hc : ∀ t, Cpt (S 0) (S t) := fun t => by
    change IsCompactOperator ((T₁.1 - (t : ℝ) • C) - (T₁.1 - ((0 : I) : ℝ) • C))
    have e : (T₁.1 - (t : ℝ) • C) - (T₁.1 - ((0 : I) : ℝ) • C) = (-(t : ℝ)) • C := by rw [Set.Icc.coe_zero]; module
    rw [e]; exact cC.smul _
  have key : ∀ (a b : FredholmOp E F) (_ : S 0 = a) (_ : S 1 = b) (k : Cpt a b) (h₁ : 𝒮.Good a) (h₂ : 𝒮.Good b) (o : Or a), Stab.move h₁ h₂ o = tr k o := by
    rintro _ _ rfl rfl k h₁ h₂ o
    obtain ⟨w, w1, rfl⟩ := exists_isOrn ⟨S, hS⟩ (0 : I) o
    exact (Stab.move_isOrn S hS (fun t => hb t t.2) w1).trans (tr_eq_of_isOrn hS w1 0 1 hc).symm
  exact key T₁ T₂ s0 s1 k h₁ h₂ o

/-- **Compact changes of the path**: `P'` differs from `P` by compact operators, and `𝒮` is good on the segment from `P 1` to `P' 1`. -/
theorem GoodAlong.of_cpt (h : GoodAlong T P 𝒮 h𝒮) {P' : C(I, FredholmOp E F)} (hc : ∀ t, Cpt (P t) (P' t)) {C : E →L[ℝ] F} (hC : (P' 1).1 = (P 1).1 - C) (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (𝒮.opL ((P 1).1 - t • C))) : GoodAlong T P' 𝒮 h𝒮 := by
  obtain ⟨κ, h', h3⟩ := h
  have g : 𝒮.Good (P' 1) := by
    have := hb 1 (right_mem_Icc.2 zero_le_one)
    rw [one_smul, ← hC] at this
    exact this
  refine ⟨κ.trans (hc 0), g, fun o => ?_⟩
  rw [← tr_trans κ (hc 0) (κ.trans (hc 0)), alongOr_tr hc, h3 o, ← Stab.move_eq_tr_of_segment (hc 1) hC h' g hb, Stab.move_move]

end Along

/-! ## 2. The path -/

section Path

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]

/-- **The path** `T + ∑_n e'_n K_n(t) r_n + t Z` from the operator with the necks of the models to `S₁`, with `Z` the difference at `t = 1`. -/
def fillPath (D : ∀ n, (X n × W n) →L[ℝ] Y n) (N : ∀ n, ℝ → X n →L[ℝ] Y n) (e : ∀ n, X n →L[ℝ] E) (e' : ∀ n, Y n →L[ℝ] F) (r : ∀ n, E →L[ℝ] X n) (r' : ∀ n, F →L[ℝ] Y n)
    (T : E →L[ℝ] F) (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (S₁ : E →L[ℝ] F) (t : ℝ) : E →L[ℝ] F :=
  T + surfC e' r (pathK D N e e' r' R A Q t) + t • (S₁ - (T + surfC e' r (pathK D N e e' r' R A Q 1)))

variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n}
  {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n}

theorem continuous_fillPath (T : E →L[ℝ] F) (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (S₁ : E →L[ℝ] F) : Continuous (fillPath D N e e' r r' T R A Q S₁) :=
  (continuous_const.add (continuous_pathK R A Q)).add (continuous_id.smul continuous_const)

theorem fillPath_zero (T : E →L[ℝ] F) (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (S₁ : E →L[ℝ] F) : fillPath D N e e' r r' T R A Q S₁ 0 = T + surfK e' N r R := by
  rw [fillPath, zero_smul, add_zero, surfC_pathK_zero]

theorem fillPath_one (T : E →L[ℝ] F) (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (S₁ : E →L[ℝ] F) : fillPath D N e e' r r' T R A Q S₁ 1 = S₁ := by
  rw [fillPath, one_smul, add_sub_cancel]

/-- **The paths for `(T, S₁)` and for `(T - K, S₁ - κ)`** differ by `(1 - t) K + t κ`. -/
theorem fillPath_sub (T K : E →L[ℝ] F) (R : 𝒩 → ℝ) (A : 𝒩 → E →L[ℝ] F) (Q : 𝒩 → F →L[ℝ] F) (S₁ κ : E →L[ℝ] F) (t : ℝ) :
    fillPath D N e e' r r' (T - K) R A Q (S₁ - κ) t = fillPath D N e e' r r' T R A Q S₁ t - ((1 - t) • K + t • κ) := by
  unfold fillPath; module

variable {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F}
  (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))

include hD in
/-- The operators of the path are near `T + ∑_n e'_n K_n r_n`, for changes `K_n` of the models with one bound. -/
theorem FillNecks.exists_fillPath_near {T : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (hE : SurfaceEnds T D ψ e e' r) {S₁ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T (A i) (Q i)‖) l (𝓝 0)) :
    ∃ M : ℝ, ∀ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, (∀ n, ModelChange (D n) (ψ n (R i n)) (ψ' n (R i n)) M (pathK D N e e' r' (R i) (A i) (Q i) t n)) ∧
      ‖fillPath D N e e' r r' T (R i) (A i) (Q i) (S₁ i) t - (T + surfC e' r (pathK D N e e' r' (R i) (A i) (Q i) t))‖ < ρ := by
  obtain ⟨M, hM⟩ := h.exists_modelChange hD hR
  refine ⟨M, fun ρ hρ => ?_⟩
  have t1 := hS.add (h.tendsto_end hE)
  rw [add_zero] at t1
  filter_upwards [hM, t1.eventually_lt_const hρ] with i h1 h2 t ht
  refine ⟨h1 t ht, ?_⟩
  rw [fillPath, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (lt_of_le_of_lt ?_ h2)
  have e1 : S₁ i - (T + surfC e' r (pathK D N e e' r' (R i) (A i) (Q i) 1)) = (S₁ i - fillLim T (A i) (Q i)) + (fillLim T (A i) (Q i) - (T + surfC e' r (pathK D N e e' r' (R i) (A i) (Q i) 1))) := by abel
  rw [e1]; exact norm_add_le _ _

include hD in
/-- **The transport along the path** to operators near `(1 + ∑ Q_n)(T + ∑ A_n)`, for every stabilization which is good at `T`. -/
theorem FillNecks.eventually_goodAlong (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {T : FredholmOp E F} (h : FillNecks T.1 D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop) (hE : SurfaceEnds T.1 D ψ e e' r)
    {S₁ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T.1 (A i) (Q i)‖) l (𝓝 0)) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T) :
    ∀ᶠ i in l, ∃ hF : ∀ t : I, (fillPath D N e e' r r' T.1 (R i) (A i) (Q i) (S₁ i) t).IsFredholm, GoodAlong T (toPath _ (continuous_fillPath _ _ _ _ _) hF) 𝒮 h𝒮 := by
  obtain ⟨M, hM⟩ := h.exists_fillPath_near hD hR hE hS
  obtain ⟨ρ, hρ, H⟩ := ends_fill_transport_clm hD hψ T hE hR 𝒮 h𝒮 M
  filter_upwards [hM ρ hρ, H] with i h1 h2
  obtain ⟨hF, h3⟩ := h2 (fun t => fillPath D N e e' r r' T.1 (R i) (A i) (Q i) (S₁ i) t) ((continuous_fillPath _ _ _ _ _).comp continuous_subtype_val) (fillPath_zero _ _ _ _ _) fun t => ⟨_, h1 t t.2⟩
  refine ⟨hF, ?_⟩
  obtain ⟨κ, h', h4⟩ := h3 (FillData.triv _)
  refine ⟨κ, h', fun o => ?_⟩
  obtain ⟨w, w1, w2, w3, -⟩ := h4 o
  have e : alongOr (toPath _ (continuous_fillPath _ _ _ _ _) hF) (w 0) = w 1 := alongOr_eq (toPath _ (continuous_fillPath _ _ _ _ _) hF) w1
  exact (congrArg (alongOr (toPath _ (continuous_fillPath _ _ _ _ _) hF)) w2.symm).trans (e.trans w3)

include hD in
/-- **The transport along the path to `S_i - κ_i`**, for collectively compact `κ_i` which converge to `K` at each vector: it is `fillPath` for `T - K` and `S_i - κ_i`, and `𝒮` is any stabilization which is good at `T - K`. -/
theorem FillNecks.eventually_goodAlong_sub (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {T K : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    (hE : SurfaceEnds T D ψ e e' r) (hK : IsCompactOperator K) {T' : FredholmOp E F} (hT' : T'.1 = T - K) {S₁ κ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T (A i) (Q i)‖) l (𝓝 0)) (hS0 : ∀ v, Tendsto (fun i => S₁ i v) l (𝓝 (T v)))
    (hκ : CollCpt κ l) (hκ0 : ∀ v, Tendsto (fun i => κ i v) l (𝓝 (K v))) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T') :
    ∀ᶠ i in l, IsCompactOperator (κ i) ∧ ∀ S₂, S₂ = S₁ i - κ i → ∃ hF : ∀ t : I, (fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) S₂ t).IsFredholm, GoodAlong T' (toPath _ (continuous_fillPath _ _ _ _ _) hF) 𝒮 h𝒮 := by
  have h1 : FillNecks T'.1 D N ψ ψ' e e' r r' l R A Q := hT' ▸ h.sub_compact hK
  have h2 : SurfaceEnds T'.1 D ψ e e' r := hT' ▸ hE.sub_compact hK
  have h3 : Tendsto (fun i => ‖(S₁ i - K) - fillLim T'.1 (A i) (Q i)‖) l (𝓝 0) := hT' ▸ h.tendsto_sub_compact hK hS
  obtain ⟨M, hM⟩ := h1.exists_fillPath_near hD hR h2 h3
  obtain ⟨ρ, hρ, H⟩ := ends_bijective hD hψ T' h2 hR 𝒮 h𝒮 M
  have h4 : ∀ᶠ i in l, ‖S₁ i - K‖ ≤ ‖T'.1‖ + ∑ n, ‖e' n‖ * (M * (‖ContinuousLinearMap.inl ℝ (X n) (W n)‖ * ‖r n‖)) + ρ / 2 := by
    filter_upwards [hM (ρ / 2) (half_pos hρ)] with i h5
    obtain ⟨k1, k2⟩ := h5 1 (right_mem_Icc.2 zero_le_one)
    rw [fillPath_one] at k2
    generalize pathK D N e e' r' (R i) (A i) (Q i) 1 = L at k1 k2
    have a1 : ‖surfC e' r L‖ ≤ ∑ n, ‖e' n‖ * (M * (‖ContinuousLinearMap.inl ℝ (X n) (W n)‖ * ‖r n‖)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (k1 n).norm_K (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (k1 n).norm_K))) (norm_nonneg _)))
    have a2 := norm_add_le (S₁ i - K - (T'.1 + surfC e' r L)) (T'.1 + surfC e' r L)
    rw [sub_add_cancel] at a2
    linarith [norm_add_le T'.1 (surfC e' r L)]
  have h5 : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - (S₁ i - K)‖ < ρ / 2 → Function.Bijective (𝒮.opL S) := by
    filter_upwards [hM (ρ / 2) (half_pos hρ), H] with i h5 h6 S' hS'
    obtain ⟨k1, k2⟩ := h5 1 (right_mem_Icc.2 zero_le_one)
    rw [fillPath_one] at k2
    refine h6 _ k1 S' ?_
    have := norm_add_le (S' - (S₁ i - K)) (S₁ i - K - (T'.1 + surfC e' r (pathK D N e e' r' (R i) (A i) (Q i) 1)))
    rw [sub_add_sub_cancel] at this
    linarith
  have h6 : ∀ v, Tendsto (fun i => (S₁ i - K) v) l (𝓝 (T'.1 v)) := fun v => by
    rw [hT']; exact (hS0 v).sub tendsto_const_nhds
  have h7 : ∀ v, Tendsto (fun i => (κ i - K) v) l (𝓝 0) := fun v => by
    have := (hκ0 v).sub (tendsto_const_nhds (x := K v))
    rwa [sub_self] at this
  filter_upwards [Stab.eventually_bijective_sub h𝒮 (half_pos hρ) h4 h5 h6 (hκ.sub (collCpt_const hK)) h7, h1.eventually_goodAlong hD hψ hR h2 h3 𝒮 h𝒮, hκ.isCompact, (hκ.sub (collCpt_const hK)).isCompact] with i b1 ⟨hF, b2⟩ b3 b4
  -- the difference of the two paths
  have e1 : ∀ t : ℝ, fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - κ i) t = fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - K) t - t • (κ i - K) := fun t => by
    unfold fillPath; module
  have c1 : ∀ t : ℝ, IsCompactOperator (t • (κ i - K)) := fun t => IsCompactOperator.smul b4 t
  have hF' : ∀ t : I, (fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - κ i) t).IsFredholm := fun t => by
    rw [e1, sub_eq_add_neg]; exact isFredholm_add_isCompactOperator (hF t) (c1 t).neg
  refine ⟨b3, ?_⟩
  rintro _ rfl
  refine ⟨hF', b2.of_cpt (C := κ i - K) (fun t => ?_) ?_ fun t ht => ?_⟩
  · change IsCompactOperator (fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - κ i) t - fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - K) t)
    rw [e1, sub_sub_cancel_left]; exact (c1 t).neg
  · change fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - κ i) 1 = fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - K) 1 - (κ i - K)
    rw [e1, one_smul]
  · change Function.Bijective (𝒮.opL (fillPath D N e e' r r' T'.1 (R i) (A i) (Q i) (S₁ i - K) 1 - t • (κ i - K)))
    rw [fillPath_one]; exact b1 t ht

end Path

end SFT.Orientation
