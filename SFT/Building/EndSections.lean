import SFT.Building.EndForms

/-!
# The sections of a bundle on a noded surface with ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 11, §18.3. The linearization of the
Cauchy–Riemann operator at a building acts on the sections of the pull-back of the tangent bundle. As in `EndForms` the bundle `V` is a
summand of a trivial bundle, so a section is a map `h : S → F` with `P h = h`. The maps are those of `EndSystem.maps`: of class
`(ℓ + m, w_m(x))` at the points `x` with weights, `0` at the punctures, with the same value at the two points of a node. The asymptotic
constants at the punctures are a separate summand of finite dimension, as in the space `ZSp`.

* `EndBundle.IsMatched`: the bundle at the nodes: `P` has a limit there, and the two limits at a node agree; `isMatched_ofSmooth`.
* **`EndBundle.secs`**: the sections of level `m`; at a node the value is in the fibre (`secs_proj`).
* **`EndBundle.sec`**: the sc-Banach space, the image of the sc-projection `h ↦ P h` (`exists_projSec`); **`secEquiv`**: its elements of
  level `m` are the sections of level `m`; `exists_opToSec`: a criterion for operators into it; `exists_secIncl`, `exists_toSec`.
* `EndBundle.cr`: `½ (P ∇h + K ∇h j) + A h` with a term `A` of order zero; **`exists_crOp`**: an sc-operator from the sections of order
  `ℓ + 1` to the forms of order `ℓ`.
* `EndBundle.EndFields`: a space `C` of finite dimension of smooth sections `X_z` for which `cr X_z` is a form of every level;
  **`exists_crFull`**: the operator `(z, h) ↦ cr (h + X_z)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {m : ℕ}

/-! ## 1. Maps which agree off the points with weights -/

/-- The points with weights have punctured neighbourhoods without such points, so a map is given by its values off these points. -/
theorem maps_eq_of_off {hℓ : 2 ≤ ℓ} {f g : X.S → F} (hf : f ∈ W.maps F ℓ hℓ m) (hg : g ∈ W.maps F ℓ hℓ m) (h : ∀ y ∉ W.pts, f y = g y) : f = g := by
  funext x
  by_cases hx : x ∈ W.pts
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    have hk : 2 ≤ ℓ + m := by omega
    have h1 := tendsto_of_end hk (W.w_pos m x) (EndSystem.end_of_mem hf hx hφ)
    have h2 := tendsto_of_end hk (W.w_pos m x) (EndSystem.end_of_mem hg hx hφ)
    have h3 : Tendsto (fun _ : ℝ × ℝ => g x - f x) (comap Prod.fst atTop) (𝓝 0) := by
      refine (sub_zero (0 : F) ▸ h1.sub h2).congr' ?_
      filter_upwards [preimage_mem_comap (Ici_mem_atTop s)] with p hp
      rw [h _ (hs p hp).2]; abel
    have h4 : NeBot (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) := comap_neBot fun t ht => by
      obtain ⟨a, ha⟩ := Filter.nonempty_of_mem ht
      exact ⟨(a, 0), ha⟩
    exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)).symm
  · exact h x hx

/-- Continuity of a map from its classes. -/
theorem continuous_of_classes {f : X.S → F} (hk : 2 ≤ ℓ)
    (h1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => f (X.polar φ p)) (f x))
    (h2 : ∀ x ∉ W.pts, SobInvHloc (ℓ + m) f x) : Continuous f := continuous_iff_continuousAt.2 fun x => by
  by_cases hx : x ∈ W.pts
  · obtain ⟨φ, hφ, h3⟩ := h1 x hx
    have h4 := hφ.continuousAt_of_tendsto (f := fun y => f y - f x) (sub_self _) (tendsto_of_end (by omega) (W.w_pos m x) h3)
    exact (h4.add (continuousAt_const (y := f x))).congr (Eventually.of_forall fun y => sub_add_cancel _ _)
  · have : Nonempty X.S := ⟨x⟩
    exact SobInvHloc.continuousAt (h2 x hx)

/-- Maps of order `ℓ + 1` are of order `ℓ`. -/
theorem maps_of_succ {f : X.S → F} (hℓ : 2 ≤ ℓ) (hf : f ∈ W.maps F (ℓ + 1) (by omega) m) : f ∈ W.maps F ℓ hℓ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_maps.1 hf
  refine mem_maps.2 ⟨h1, h2, h3, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, hφ, h6⟩ := h4 x hx
    exact ⟨φ, hφ, EndClass.mono (by omega) h6⟩
  · have : Nonempty X.S := ⟨x⟩
    exact LocClass.mono (X := X.conn) (by omega) (h5 x hx)

end SFT.EndSystem

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (B : W.EndBundle F) {ℓ m : ℕ} {x y : X.S}

/-! ## 2. The sections -/

/-- **The bundle at the nodes**: at the points of the pairs `P` has the limit `P x`, of every class of the system, and the limits at the
two points of a pair agree. At the punctures no condition is imposed. -/
structure IsMatched : Prop where
  lim : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => B.P (X.polar φ p)) (B.P x)
  pair : ∀ x y, s(x, y) ∈ W.D → B.P x = B.P y

/-- **The sections of level `m`.** -/
def secs (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : Submodule ℝ (X.S → F) where
  carrier := {h | h ∈ W.maps F ℓ hℓ m ∧ ∀ y ∉ W.pts, B.P y (h y) = h y}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun y hy => by rw [Pi.add_apply, map_add, hf.2 y hy, hg.2 y hy]⟩
  zero_mem' := ⟨zero_mem _, fun y _ => map_zero _⟩
  smul_mem' c f hf := ⟨Submodule.smul_mem _ c hf.1, fun y hy => by rw [Pi.smul_apply, map_smul, hf.2 y hy]⟩

variable {h : X.S → F}

section Space

variable {hℓ : 2 ≤ ℓ}

lemma mem_secs : h ∈ B.secs ℓ hℓ m ↔ h ∈ W.maps F ℓ hℓ m ∧ ∀ y ∉ W.pts, B.P y (h y) = h y := Iff.rfl

variable {B} in
/-- `h ↦ P h` preserves the maps of level `m`. -/
theorem IsMatched.proj_mem (hB : B.IsMatched) (hh : h ∈ W.maps F ℓ hℓ m) : (fun y => B.P y (h y)) ∈ W.maps F ℓ hℓ m := by
  obtain ⟨-, h2, h3, h4, h5⟩ := mem_maps.1 hh
  have c1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧
      EndClass (ℓ + m) (W.w m x) (fun p => B.P (X.polar φ p) (h (X.polar φ p))) (B.P x (h x)) := fun x hx => by
    by_cases hΓ : x ∈ W.Γ
    · obtain ⟨φ, hφ, h6⟩ := h4 x hx
      refine ⟨φ, hφ, ((B.P_coeff.bdd x hx φ hφ).mul_end h6).congr (s₁ := 0) fun p _ => ?_⟩
      rw [h2 x hΓ, map_zero, sub_zero, sub_zero]
    · obtain ⟨φ, hφ, h6⟩ := hB.lim x hx hΓ
      have h7 := (B.P_coeff.bdd x hx φ hφ).mul_end (EndSystem.end_of_mem hh hx hφ)
      have h8 := (h6 (ℓ + m) m (by omega)).clm (ContinuousLinearMap.apply ℝ F (h x))
      refine ⟨φ, hφ, (h7.add h8).congr (s₁ := 0) fun p _ => ?_⟩
      simp only [ContinuousLinearMap.apply_apply, map_sub]; abel
  have c2 : ∀ x ∉ W.pts, SobInvHloc (ℓ + m) (fun y => B.P y (h y)) x := fun x hx => by
    have : Nonempty X.S := ⟨x⟩
    exact sobInvHloc_mul (X := X.conn) ((EndSystem.eventually_notMem hx).mono fun z hz => B.P_coeff.smooth z hz) (h5 x hx)
  exact mem_maps.2 ⟨continuous_of_classes hℓ c1 c2, fun x hx => by rw [h2 x hx, map_zero], fun x y hxy => by
    rw [h3 x y hxy, hB.pair x y hxy], c1, c2⟩

variable {B} in
theorem IsMatched.proj_mem_secs (hB : B.IsMatched) (hh : h ∈ W.maps F ℓ hℓ m) : (fun y => B.P y (h y)) ∈ B.secs ℓ hℓ m :=
  ⟨hB.proj_mem hh, fun y hy => B.P_P y hy _⟩

variable {B} in
/-- **The value of a section is in the fibre at every point**, also at the nodes. -/
theorem secs_proj (hB : B.IsMatched) (hh : h ∈ B.secs ℓ hℓ m) (y : X.S) : B.P y (h y) = h y :=
  congrFun (maps_eq_of_off (hB.proj_mem hh.1) hh.1 hh.2) y

/-! ## 3. The sc-Banach space of the sections -/

variable {B}

/-- **The sc-projection `h ↦ P h`.** -/
theorem exists_projSec (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) : ∃ Q : ScOperator (W.sp F ℓ hℓ) (W.sp F ℓ hℓ),
    ∀ m v y, W.ev F hℓ m y (Q m v) = B.P y (W.ev F hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (fun y => B.P y ∘L W.ev F hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]; exact hB.proj_mem (EndSystem.ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]⟩

/-- The projection. -/
def projS (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) : ScOperator (W.sp F ℓ hℓ) (W.sp F ℓ hℓ) := (exists_projSec hB hℓ).choose

lemma projS_ev (hB : B.IsMatched) (v : (W.sp F ℓ hℓ) m) (y : X.S) : W.ev F hℓ m y (projS hB hℓ m v) = B.P y (W.ev F hℓ m y v) :=
  (exists_projSec hB hℓ).choose_spec m v y

lemma projS_eq_iff (hB : B.IsMatched) (v : (W.sp F ℓ hℓ) m) : projS hB hℓ m v = v ↔ (fun y => W.ev F hℓ m y v) ∈ B.secs ℓ hℓ m := by
  constructor
  · intro h1
    exact ⟨EndSystem.ev_mem v, fun y _ => by rw [← projS_ev hB, h1]⟩
  · intro h1
    exact EndSystem.ev_injective fun y => by rw [projS_ev]; exact secs_proj hB h1 y

lemma projS_proj (hB : B.IsMatched) (v : (W.sp F ℓ hℓ) 0) : projS hB hℓ 0 (projS hB hℓ 0 v) = projS hB hℓ 0 v :=
  (projS_eq_iff hB _).2 (by simp only [projS_ev]; exact hB.proj_mem_secs (EndSystem.ev_mem v))

/-- The sections in the space of maps. -/
def subS (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) : Submodule ℝ ((W.sp F ℓ hℓ) 0) :=
  LinearMap.ker ((ContinuousLinearMap.id ℝ _ - projS hB hℓ 0 : (W.sp F ℓ hℓ) 0 →L[ℝ] (W.sp F ℓ hℓ) 0) :
    (W.sp F ℓ hℓ) 0 →ₗ[ℝ] (W.sp F ℓ hℓ) 0)

/-- **The sections form an sc-subspace** of the space of maps: the smooth points are dense on every level. -/
theorem isScSubspace_subS (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) : (W.sp F ℓ hℓ).IsScSubspace (subS hB hℓ) :=
  isScSubspace_of_proj (projS hB hℓ) (projS_proj hB)

/-- **The sc-Banach space of the sections of the bundle.** -/
def sec (hB : B.IsMatched) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ScBanach := (W.sp F ℓ hℓ).ofSubspace (isScSubspace_subS hB hℓ)

variable (hB : B.IsMatched)

/-- The section as an element of the space of maps. -/
def incS (hℓ : 2 ≤ ℓ) (m : ℕ) : (sec hB ℓ hℓ) m →L[ℝ] (W.sp F ℓ hℓ) m := ((W.sp F ℓ hℓ).levelSub (subS hB hℓ) m).subtypeL

lemma incS_toBase (v : (sec hB ℓ hℓ) m) : incS hB hℓ 0 ((sec hB ℓ hℓ).toBase m v) = (W.sp F ℓ hℓ).toBase m (incS hB hℓ m v) :=
  (W.sp F ℓ hℓ).ofSubspaceScale_coe_toBase (isScSubspace_subS hB hℓ).isClosed m v

lemma mem_subS (v : (W.sp F ℓ hℓ) m) : v ∈ (W.sp F ℓ hℓ).levelSub (subS hB hℓ) m ↔ (fun y => W.ev F hℓ m y v) ∈ B.secs ℓ hℓ m := by
  rw [ScBanach.mem_levelSub, ← projS_eq_iff hB]
  change (W.sp F ℓ hℓ).toBase m v - projS hB hℓ 0 ((W.sp F ℓ hℓ).toBase m v) = 0 ↔ _
  rw [sub_eq_zero, ← (projS hB hℓ).toBase_comm]
  exact ⟨fun h => ((W.sp F ℓ hℓ).toBase_injective m h).symm, fun h => by rw [h]⟩

/-- **The value of a section at `y`.** -/
def sev (hℓ : 2 ≤ ℓ) (m : ℕ) (y : X.S) : (sec hB ℓ hℓ) m →L[ℝ] F := W.ev F hℓ m y ∘L incS hB hℓ m

theorem sev_mem (v : (sec hB ℓ hℓ) m) : (fun y => sev hB hℓ m y v) ∈ B.secs ℓ hℓ m := (mem_subS hB _).1 v.2

/-- The value is in the fibre, at every point. -/
theorem sev_proj (v : (sec hB ℓ hℓ) m) (y : X.S) : B.P y (sev hB hℓ m y v) = sev hB hℓ m y v := secs_proj hB (sev_mem hB v) y

theorem sev_inj {v w : (sec hB ℓ hℓ) m} (h : ∀ y, sev hB hℓ m y v = sev hB hℓ m y w) : v = w := Subtype.ext (EndSystem.ev_injective h)

theorem exists_sec (hh : h ∈ B.secs ℓ hℓ m) : ∃ v : (sec hB ℓ hℓ) m, ∀ y, sev hB hℓ m y v = h y := by
  obtain ⟨w, hw⟩ := EndSystem.exists_ev hh.1
  exact ⟨⟨w, (mem_subS hB w).2 (by simpa only [hw] using hh)⟩, hw⟩

theorem sev_base (v : (sec hB ℓ hℓ) m) (y : X.S) : sev hB hℓ 0 y ((sec hB ℓ hℓ).toBase m v) = sev hB hℓ m y v := by
  rw [sev, ContinuousLinearMap.comp_apply, incS_toBase, EndSystem.ev_toBase]; rfl

/-- **The elements of level `m` are the sections of level `m`.** -/
def secEquiv (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : (sec hB ℓ hℓ) m ≃ₗ[ℝ] B.secs ℓ hℓ m :=
  LinearEquiv.ofBijective
    { toFun := fun v => ⟨fun y => sev hB hℓ m y v, sev_mem hB v⟩
      map_add' := fun v w => Subtype.ext (funext fun y => map_add _ v w)
      map_smul' := fun c v => Subtype.ext (funext fun y => map_smul _ c v) }
    ⟨fun v w hvw => sev_inj hB fun y => congrFun (congrArg Subtype.val hvw) y, fun h => by
      obtain ⟨v, hv⟩ := exists_sec hB h.2
      exact ⟨v, Subtype.ext (funext hv)⟩⟩

theorem secEquiv_apply (v : (sec hB ℓ hℓ) m) (y : X.S) : (secEquiv hB ℓ hℓ m v : X.S → F) y = sev hB hℓ m y v := rfl

/-- **Operators into the space of sections**: `c_y`, `y ∈ S`, are continuous linear maps on `E₀` such that for `v` of level `m` the map
`y ↦ c_y v` is a section of level `m`. -/
theorem exists_opToSec {E : ScBanach} (c : X.S → E 0 →L[ℝ] F) (h : ∀ m (v : E m), (fun y => c y (E.toBase m v)) ∈ B.secs ℓ hℓ m) :
    ∃ T : ScOperator E (sec hB ℓ hℓ), ∀ m v y, sev hB hℓ m y (T m v) = c y (E.toBase m v) := by
  have key : ∀ a b : F, (∀ i, p1wiCo F i a = p1wiCo F i b) → a = b := fun a b hab => by
    rw [← p1wiCo_sum a, ← p1wiCo_sum b]; simp only [hab]
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := E) (E' := sec hB ℓ hℓ)
    (Λ := fun q : X.S × Fin (Module.finrank ℝ F) => p1wiCo F q.2 ∘L sev hB hℓ 0 q.1)
    (fun v hv => sev_inj hB fun y => key _ _ fun i => (hv (y, i)).trans (by simp))
    (fun q => p1wiCo F q.2 ∘L c q.1) fun m v => by
      obtain ⟨w, hw⟩ := exists_sec hB (h m v)
      exact ⟨w, fun q => congrArg (p1wiCo F q.2) ((sev_base hB w q.1).trans (hw q.1))⟩
  refine ⟨T, fun m v y => ?_⟩
  rw [← sev_base, T.toBase_comm]
  exact key _ _ fun i => hT _ (y, i)

/-- The inclusion of the sections into the maps, as an sc-operator. -/
theorem exists_secIncl (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (sec hB ℓ hℓ) (W.sp F ℓ hℓ), ∀ m v y, W.ev F hℓ m y (T m v) = sev hB hℓ m y v := by
  obtain ⟨T, hT⟩ := exists_opTo (E := sec hB ℓ hℓ) (W := W) (hℓ := hℓ) (fun y => sev hB hℓ 0 y) fun m v => by
    simp only [sev_base]; exact (sev_mem hB v).1
  exact ⟨T, fun m v y => by rw [hT, sev_base]⟩

/-- The projection `h ↦ P h` onto the sections, as an sc-operator. -/
theorem exists_toSec (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (W.sp F ℓ hℓ) (sec hB ℓ hℓ), ∀ m v y, sev hB hℓ m y (T m v) = B.P y (W.ev F hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opToSec hB (hℓ := hℓ) (fun y => B.P y ∘L W.ev F hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]; exact hB.proj_mem_secs (EndSystem.ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]⟩

end Space

/-! ## 4. The Cauchy–Riemann operator on the sections -/

variable {B}

variable (B) in
/-- **`½ (P ∇h + K ∇h j) + A h`**, for `y` off the points of `W`. -/
def cr (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (h : X.S → F) (y : X.S) : E2 →L[ℝ] F :=
  open Classical in B.dbar h y + if y ∈ W.pts then 0 else A y (h y)

lemma cr_off (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (h : X.S → F) (hy : y ∉ W.pts) : B.cr A h y = B.dbar h y + A y (h y) := by rw [cr, if_neg hy]

lemma cr_pt (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (h : X.S → F) (hy : y ∈ W.pts) : B.cr A h y = 0 := by rw [cr, if_pos hy, dbar, if_pos hy, add_zero]

/-- The operator on sums, at a point where the maps are differentiable. -/
lemma cr_add (A : X.S → F →L[ℝ] E2 →L[ℝ] F) {h g : X.S → F} (hh : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y)
    (hg : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g y) (y : X.S) :
    B.cr A (fun z => h z + g z) y = B.cr A h y + B.cr A g y := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt A _ hy, cr_pt A _ hy, cr_pt A _ hy, add_zero]
  have h1 : X.d (fun z => h z + g z) y = X.d h y + X.d g y := mfderiv_add (hh y hy) (hg y hy)
  ext1 v
  rw [cr_off A _ hy, cr_off A _ hy, cr_off A _ hy]
  simp only [_root_.add_apply, dbar_apply B _ hy, h1, map_add, smul_add]
  abel

/-- Maps of order `≥ 3` are differentiable off the points of `W`. -/
theorem mdiff_of_maps {hℓ : 2 ≤ ℓ} (h3 : 3 ≤ ℓ) (hh : h ∈ W.maps F ℓ hℓ m) (hy : y ∉ W.pts) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y :=
  NodedSurface.mdiff_of_hloc (k := ℓ + m) (by omega) ((EndSystem.eventually_notMem hy).mono fun _ hz => EndSystem.hloc_of_mem hh hz)

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (hA : B.IsZeroOrder A)

/-- **The Cauchy–Riemann operator on the maps.** -/
theorem exists_crMap (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (W.sp F (ℓ + 1) (by omega)) (B.sp ℓ hℓ),
    ∀ m v y, B.ev hℓ m y (T m v) = B.cr A (fun z => W.ev F (by omega) m z v) y := by
  obtain ⟨T, hT⟩ := B.exists_dbarOp hℓ
  obtain ⟨Z, hZ⟩ := hA.exists_op hℓ
  obtain ⟨I, hI⟩ := exists_opTo (E := W.sp F (ℓ + 1) (by omega)) (W := W) (hℓ := hℓ) (fun y => W.ev F (by omega) 0 y) fun m v => by
    simp only [EndSystem.ev_toBase]; exact maps_of_succ hℓ (EndSystem.ev_mem v)
  refine ⟨T.add (Z.comp I), fun m v y => ?_⟩
  change B.ev hℓ m y (T m v + Z m (I m v)) = _
  rw [map_add, hT]
  by_cases hy : y ∈ W.pts
  · rw [cr, if_pos hy, (B.ev_mem_forms (Z m (I m v))).1.zero y hy]
  · rw [cr, if_neg hy, hZ m _ y hy, hI, EndSystem.ev_toBase]

/-- **The Cauchy–Riemann operator on the sections of the bundle** is an sc-operator from the sections of order `ℓ + 1` to the forms of
order `ℓ`. -/
theorem exists_crOp (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (sec hB (ℓ + 1) (by omega)) (B.sp ℓ hℓ),
    ∀ m v y, B.ev hℓ m y (T m v) = B.cr A (fun z => sev hB (by omega) m z v) y := by
  obtain ⟨T, hT⟩ := exists_crMap hA hℓ
  obtain ⟨I, hI⟩ := exists_secIncl hB (ℓ := ℓ + 1) (by omega)
  exact ⟨T.comp I, fun m v y => by
    have h1 := hT m (I m v) y
    simp only [hI] at h1
    exact h1⟩

/-! ## 5. The asymptotic constants at the punctures -/

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

variable (B A C) in
/-- **A space of smooth sections of finite dimension** with `cr X_z` in the forms of every level: near a puncture `X_z` is, for example, the
variation of the asymptotic cylinder by a shift in `ℝ` and along the periodic orbit. -/
structure EndFields where
  X : C →ₗ[ℝ] X.S → F
  smooth : ∀ z, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (X z) y
  proj : ∀ z, ∀ y ∉ W.pts, B.P y (X z y) = X z y
  mem : ∀ z ℓ m, 2 ≤ ℓ → B.cr A (X z) ∈ B.forms ℓ m

/-- **The operator with the asymptotic constants**, `(z, h) ↦ cr (h + X_z)`, from `C ⊕ sections` to the forms. -/
theorem EndFields.exists_crFull (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator ((ScBanach.const C).prod (sec hB (ℓ + 1) (by omega))) (B.sp ℓ hℓ), ∀ m (z : C) (v : (sec hB (ℓ + 1) (by omega)) m) y,
      B.ev hℓ m y (T m (z, v)) = B.cr A (fun x => sev hB (by omega) m x v + Z.X z x) y := by
  obtain ⟨T, hT⟩ := exists_crOp hB hA hℓ
  have hd : ∀ z, ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (Z.X z) y := fun z y hy => (Z.smooth z y hy).mdifferentiableAt (by simp)
  let c : X.S → C →ₗ[ℝ] E2 →L[ℝ] F := fun y =>
    { toFun := fun z => B.cr A (Z.X z) y
      map_add' := fun z z' => by rw [map_add]; exact cr_add A (hd z) (hd z') y
      map_smul' := fun a z => by
        rw [RingHom.id_apply, map_smul]
        by_cases hy : y ∈ W.pts
        · rw [cr_pt A _ hy, cr_pt A _ hy, smul_zero]
        · have h1 : X.d (a • Z.X z) y = a • X.d (Z.X z) y := const_smul_mfderiv (hd z y hy) a
          ext1 v
          rw [cr_off A _ hy, cr_off A _ hy]
          simp only [_root_.add_apply, _root_.smul_apply, dbar_apply B _ hy, h1, Pi.smul_apply, map_smul, smul_add]
          rw [smul_comm a, smul_comm a] }
  obtain ⟨T', hT'⟩ := B.exists_opForm (E := ScBanach.const C) (hℓ := hℓ) (fun y => LinearMap.toContinuousLinearMap (c y)) fun m z => by
    have h1 : (ScBanach.const C).toBase m z = z := ScBanach.const_toBase C m z
    rw [h1]; exact Z.mem z ℓ m hℓ
  refine ⟨(T'.comp (ScBanach.prodFstOp _ _)).add (T.comp (ScBanach.prodSndOp _ _)), fun m z v y => ?_⟩
  change B.ev hℓ m y (T' m z + T m v) = _
  rw [map_add, hT, hT', ScBanach.const_toBase, add_comm]
  exact (cr_add (B := B) A (fun y hy => mdiff_of_maps (by omega) (sev_mem hB v).1 hy) (hd z) y).symm

/-- **The Cauchy–Riemann operator with the asymptotic constants** as an sc-operator. -/
def EndFields.crFull (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) :
    ScOperator ((ScBanach.const C).prod (sec hB (ℓ + 1) (by omega))) (B.sp ℓ hℓ) := (Z.exists_crFull hB hA hℓ).choose

theorem EndFields.crFull_ev (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) (z : C)
    (v : (sec hB (ℓ + 1) (by omega)) m) (y : X.S) :
    B.ev hℓ m y (Z.crFull hB hA hℓ m (z, v)) = B.cr A (fun x => sev hB (by omega) m x v + Z.X z x) y :=
  (Z.exists_crFull hB hA hℓ).choose_spec m z v y

/-! ## 6. Examples -/

/-- Smooth functions at a point, read in polar coordinates, are of every class with a weight below `2π`. -/
theorem endClass_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : X.S → V}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {k : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 2 * Real.pi) : EndClass k δ (fun p => f (X.polar φ p)) (f x) := by
  refine end_of_coords h0 fun L => ?_
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun z => L (f (φ.symm z) - f x)) z := by
    have h3 : φ.target ∈ 𝓝 (0 : ℂ) := φ.open_target.mem_nhds (hφ.2.1 ▸ φ.map_source hφ.1)
    filter_upwards [h3] with z hz
    exact L.contDiff.contDiffAt.comp z ((contMDiffAt_iff_contDiffAt.1 ((hf _).comp z (hφ.smooth_symm z hz))).sub contDiffAt_const)
  obtain ⟨b, r, hb, hr, he⟩ := exists_smooth_germ h2
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  have h4 : b 0 = 0 := by
    have h5 := he.self_of_nhds
    have h6 : φ.symm 0 = x := by rw [← hφ.2.1, φ.left_inv hφ.1]
    rw [h6, sub_self, map_zero] at h5
    exact h5
  exact (end_of_smooth hk h0 h1 (g := fun q : ℝ × ℂ => b q.2) (hb.comp contDiff_snd) (fun _ _ => rfl) fun _ => h4).congr (s₁ := s₁)
    fun p hp => hs₁ p hp

/-- Smooth bundles on the closed surface whose fibres at the two points of each pair agree. -/
theorem isMatched_ofSmooth {P K : X.S → F →L[ℝ] F} (hP : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ P)
    (hK : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ K) (h1 : ∀ y v, P y (P y v) = P y v) (h2 : ∀ y v, K y (K y v) = -P y v)
    (h3 : ∀ y v, P y (K y v) = K y v) (h4 : ∀ y v, K y (P y v) = K y v) (hD : ∀ x y, s(x, y) ∈ W.D → P x = P y) :
    (ofSmooth (W := W) hP hK h1 h2 h3 h4).IsMatched :=
  ⟨fun x _ _ => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, fun k m hk => endClass_smooth hP hφ hk (W.w_pos m x).le (W.lt m x)⟩, hD⟩

/-- The trivial bundle. -/
theorem isMatched_const (W : EndSystem X) (J₀ : F →L[ℝ] F) (hJ : ∀ v, J₀ (J₀ v) = -v) : (EndBundle.const W J₀ hJ).IsMatched :=
  isMatched_ofSmooth _ _ _ _ _ _ fun _ _ _ => rfl

/-- `A = 0` is a term of order zero. -/
theorem isZeroOrder_zero (B : W.EndBundle F) : B.IsZeroOrder 0 := by
  refine ⟨fun y _ u v => by simp, fun y _ => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    exact ⟨φ, hφ, Eventually.of_forall fun z =>
      (contMDiffAt_const (c := (0 : F →L[ℝ] F))).congr_of_eventuallyEq (Eventually.of_forall fun w => ContinuousLinearMap.ext fun u => rfl)⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    refine ⟨φ, hφ, BddEnd.const 0, fun _ k m => ?_⟩
    have h1 := EndClass.const (F := F →L[ℝ] F) (k := k) (W.w_pos m x).le 0
    rw [EndClass] at h1
    exact h1.congr (s₁ := 0) fun p _ => sub_zero _

/-- `dbar h` is a form of every level if `h` is smooth off the points of `W` and `dbar h = 0` near these points. -/
theorem dbar_mem_of_eventually (hℓ : 2 ≤ ℓ) (h1 : ∀ y ∉ W.pts, SobInvHloc (ℓ + m + 1) h y) (h2 : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝[≠] x, B.dbar h y = 0) :
    B.dbar h ∈ B.forms ℓ m := by
  refine ⟨B.isForm_dbar h, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (h2 x hx)
    have h3 := EndClass.const (F := F) (k := ℓ + m) (W.w_pos m x).le 0
    rw [EndClass] at h3
    exact ⟨φ, hφ, h3.congr (s₁ := s) fun p hp => by rw [show B.dbar h (X.polar φ p) = 0 from (hs p hp).2]; exact sub_zero _⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have : Nonempty X.S := ⟨y⟩
    have hk : 2 ≤ ℓ + m := by omega
    have hn := EndSystem.eventually_notMem hy
    have c1 := sobInvHloc_mul (X := X.conn) (hn.mono fun z hz => B.P_coeff.smooth z hz) (NodedSurface.hloc_d hk (hn.mono h1) hφ hφ.1 1)
    have c2 := sobInvHloc_mul (X := X.conn) (hn.mono fun z hz => B.K_coeff.smooth z hz) (NodedSurface.hloc_d hk (hn.mono h1) hφ hφ.1 Complex.I)
    have c3 : SobInvHloc (ℓ + m) (fun z => B.P z (X.d h z (X.vec φ z 1)) + B.K z (X.d h z (X.vec φ z Complex.I))) y := SobInvAt.add c1 c2
    refine ⟨φ, hφ, NodedSurface.hloc_congr (NodedSurface.hloc_clm c3 ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ F)) ?_⟩
    filter_upwards [hn, φ.open_source.mem_nhds hφ.1] with z hz hzs
    rw [dbar_apply B h hz, hφ.J_vec hzs, mul_one]; rfl

/-- **An example of asymptotic constants**: in the trivial bundle the maps `y ↦ f(y) z`, `z ∈ F`, for a smooth function `f` which is constant
near the points of `W`. -/
def constFields (J₀ : F →L[ℝ] F) (hJ : ∀ v, J₀ (J₀ v) = -v) {f : X.S → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f)
    (hn : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, f y = f x) : (EndBundle.const W J₀ hJ).EndFields 0 F where
  X := { toFun := fun z y => f y • z
         map_add' := fun z z' => funext fun y => smul_add _ _ _
         map_smul' := fun a z => funext fun y => smul_comm _ _ _ }
  smooth := fun z y _ => (((ContinuousLinearMap.id ℝ ℝ).smulRight z).contDiff.contMDiff.contMDiffAt).comp y (hf y)
  proj := fun _ _ _ => rfl
  mem := fun z ℓ m hℓ => by
    have h1 : (EndBundle.const W J₀ hJ).cr 0 (fun y => f y • z) = (EndBundle.const W J₀ hJ).dbar fun y => f y • z := funext fun y => by
      rw [cr]; simp
    change (EndBundle.const W J₀ hJ).cr 0 (fun y => f y • z) ∈ _
    rw [h1]
    refine dbar_mem_of_eventually hℓ (fun y _ => NodedSurface.hloc_of_smooth (Eventually.of_forall fun z => hf z) z) fun x hx => ?_
    refine nhdsWithin_le_nhds ?_
    filter_upwards [eventually_eventually_nhds.2 (hn x hx)] with y hy
    have h2 : X.d (fun y => f y • z) y = 0 := by
      have h3 : (fun y => f y • z) =ᶠ[𝓝 y] fun _ => f x • z := hy.mono fun w hw => congrArg (· • z) hw
      rw [NodedSurface.d, h3.mfderiv_eq]; exact mfderiv_const
    by_cases hyW : y ∈ W.pts
    · rw [dbar, if_pos hyW]
    · ext1 v; rw [dbar_apply _ _ hyW, h2]; simp

end SFT.EndSystem.EndBundle
