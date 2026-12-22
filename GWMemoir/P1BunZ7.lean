import GWMemoir.P1BunT12

/-!
# The bundle transitions from realisations of the fibres by `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the bundle `W` of
`(0,1)`-forms along the stable maps, with the morphisms `ξ' ↦ ξ' ∘ Tφ`, pp. 7–8), §3.6
(Proposition 3.39, p. 98) and Section 4 (Theorem 1.12, p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the
family `P1GData2`.

`GWMemoir.p1bu1_ordTrans` gives the bundle transitions from the fibre charts `Φ_i(x)` over the
overlaps with `Ψ_sm` and coordinates `T_i(x) : L_i(x) → X` at the points isomorphic to no object
of `Ψ_sm` (`p1btZ`).  The set `p1btZ` contains the points with a node and also glued points
(`a ≠ 0`) whose map lies beyond the radius of `Ψ_sm` (`GWMemoir.P1GlGl3`).  A point with a node
need not be a limit of points of the overlap with `Ψ_sm`, so the coordinates `T` are not
determined by the `Φ_i`; what makes the two families fit is that both are the pull-back of forms.

Here a *realisation* `P1Bz7Real` relates a vector `v` of the fibre `L_i(x)` to the forms `ξ` on
the domain of the stable map `Ψ_i(x)` which it represents.  A map `t : L_i(x) → L_j(y)` is
*geometric* (`P1Bz7Real.Geo`) if `ξ` represented by `v` implies `f_* ξ` represented by `t v`, for
the isomorphism `f : Ψ_i(x) ≅ Ψ_j(y)`.

## Main results

* `P1Bz7Real.geo_unique`, `geo_refl`, `geo_comp`, `geo_sec`: geometric maps are unique, contain
  the identity, compose, and carry `g_i(x)` to `g_j(y)`; `geo_cx`: they commute with complex
  structures `J_i(x)` which represent `ξ ↦ ξ ∘ j`;
* `P1Bz7Coc`: fibre transitions `t` at the points of `p1btZ` with the cocycle identity and
  `t g_i = g_j`; **`p1bz7_zero`**: explicit `T`, `T⁻¹` with `P1BtZero` and `T⁻¹_j T_i = t_{ij}`;
  `p1bz7_coc_of_zero`: conversely `P1BtZero` gives such a `t`;
* **`p1bz7_coc_of_geo`**: `P1Bz7Coc` from geometric maps between isomorphic points of `p1btZ`;
* **`p1bz7_T_geo`**: if the fibre charts `Φ_i` are geometric, the whole cocycle `p1bu1T` is;
  **`p1bz7_cxFor`**: then it is complex linear for the `J_i(x)` (`P1Bu1CxFor`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x}

local notation "ΨB" => p1gbΨ D In h322
local notation "ZB" => p1btZ D In h322

/-- The stable map `Ψ_i(x)`. -/
abbrev p1bz7Ob (D : P1GData2 nN nT nC) (i : P1GIdx nN nT nC) (x : (p1g2Psi D i).O) :
    StableMap omS2 3 3 D.d := ((p1g2Psi D i).obj x).1

/-! ## 1. Fibre transitions at the points off `Ψ_sm` and the coordinates `T` -/

section Zero

variable (D In h322 B g) in
/-- **Fibre transitions at the points isomorphic to no object of `Ψ_sm`**: maps
`t_{ij}(x, y) : L_i(x) → L_j(y)` with `t_{ii}(x, x) = 1`, the cocycle identity and
`t_{ij}(x, y) g_i(x) = g_j(y)` at isomorphic such points. -/
structure P1Bz7Coc where
  t : ∀ i j (x : (ΨB i).O) (y : (ΨB j).O), (B i).rep.L x →L[ℝ] (B j).rep.L y
  refl : ∀ i x, ZB i x → ∀ v, t i i x x v = v
  comp : ∀ i j k x y z, ZB i x → MBRel (ΨB) i x j y → MBRel (ΨB) j y k z →
    ∀ v, t j k y z (t i j x y v) = t i k x z v
  sec : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y → t i j x y (g i x) = g j y

variable (D In h322) in
/-- The points of all charts. -/
abbrev p1bz7P := Σ i, (ΨB i).O

variable (D In h322 B) in
/-- **The space of the coordinates `T`**: the bounded families of vectors of the fibres of all
charts. -/
abbrev p1bz7X : Type 1 := lp (fun p : p1bz7P D In h322 => (B p.1).rep.L p.2) ∞

variable (D In h322) in
/-- A point chosen in the isomorphism class of `p`. -/
def p1bz7C (p : p1bz7P D In h322) : p1bz7P D In h322 :=
  @Classical.epsilon _ ⟨p⟩ fun q : p1bz7P D In h322 => MBRel (ΨB) p.1 p.2 q.1 q.2

theorem p1bz7C_rel (p : p1bz7P D In h322) :
    MBRel (ΨB) p.1 p.2 (p1bz7C D In h322 p).1 (p1bz7C D In h322 p).2 :=
  @Classical.epsilon_spec _ (fun q : p1bz7P D In h322 => MBRel (ΨB) p.1 p.2 q.1 q.2) ⟨p, rfl⟩

theorem p1bz7C_eq {p q : p1bz7P D In h322} (h : MBRel (ΨB) p.1 p.2 q.1 q.2) :
    p1bz7C D In h322 p = p1bz7C D In h322 q := by
  have e : (fun r : p1bz7P D In h322 => MBRel (ΨB) p.1 p.2 r.1 r.2) =
      fun r => MBRel (ΨB) q.1 q.2 r.1 r.2 :=
    funext fun r => propext ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  unfold p1bz7C
  simp only [e]

open scoped Classical in
/-- **The coordinates** `T_i(x) v = t(v)` at the chosen point of the class of `x`, `0` at the other
points. -/
def p1bz7T (H : P1Bz7Coc D In h322 B g) (i) (x : (ΨB i).O) :
    (B i).rep.L x →L[ℝ] p1bz7X D In h322 B :=
  (lp.singleContinuousLinearMap ℝ (fun p : p1bz7P D In h322 => (B p.1).rep.L p.2) ∞
    (p1bz7C D In h322 ⟨i, x⟩)).comp
      (H.t i (p1bz7C D In h322 ⟨i, x⟩).1 x (p1bz7C D In h322 ⟨i, x⟩).2)

/-- **The left inverses** `T⁻¹_i(x) w = t(w_c)`, `c` the chosen point of the class of `x`. -/
def p1bz7Ti (H : P1Bz7Coc D In h322 B g) (i) (x : (ΨB i).O) :
    p1bz7X D In h322 B →L[ℝ] (B i).rep.L x :=
  (H.t (p1bz7C D In h322 ⟨i, x⟩).1 i (p1bz7C D In h322 ⟨i, x⟩).2 x).comp
    (lp.evalCLM ℝ (fun p : p1bz7P D In h322 => (B p.1).rep.L p.2) ∞ (p1bz7C D In h322 ⟨i, x⟩))

/-- **`T⁻¹_j(y) T_i(x) = t_{ij}(x, y)`** at isomorphic points. -/
theorem p1bz7_Ti_T (H : P1Bz7Coc D In h322 B g) {i j} {x : (ΨB i).O} {y : (ΨB j).O}
    (hx : ZB i x) (h : MBRel (ΨB) i x j y) (v : (B i).rep.L x) :
    p1bz7Ti H j y (p1bz7T H i x v) = H.t i j x y v := by
  classical
  have key : ∀ c : p1bz7P D In h322, p1bz7C D In h322 ⟨i, x⟩ = c → MBRel (ΨB) i x c.1 c.2 →
      H.t c.1 j c.2 y ((lp.single ∞ (p1bz7C D In h322 ⟨i, x⟩)
        (H.t i (p1bz7C D In h322 ⟨i, x⟩).1 x (p1bz7C D In h322 ⟨i, x⟩).2 v) :
          p1bz7X D In h322 B) c) = H.t i j x y v := by
    rintro c rfl hc
    rw [lp.single_apply_self]
    exact H.comp i _ j x _ y hx hc (hc.symm.trans h) v
  exact key _ (p1bz7C_eq (p := ⟨i, x⟩) (q := ⟨j, y⟩) h)
    (h.trans (p1bz7C_rel (D := D) (In := In) (h322 := h322) ⟨j, y⟩))

/-- `T_i(x)` and `T_j(y) t_{ij}(x, y)` agree at isomorphic points. -/
theorem p1bz7_T_t (H : P1Bz7Coc D In h322 B g) {i j} {x : (ΨB i).O} {y : (ΨB j).O}
    (hx : ZB i x) (h : MBRel (ΨB) i x j y) (v : (B i).rep.L x) :
    p1bz7T H j y (H.t i j x y v) = p1bz7T H i x v := by
  classical
  have key : ∀ c c' : p1bz7P D In h322, c = c' → MBRel (ΨB) j y c.1 c.2 →
      (lp.single ∞ c (H.t j c.1 y c.2 (H.t i j x y v)) : p1bz7X D In h322 B) =
        lp.single ∞ c' (H.t i c'.1 x c'.2 v) := by
    rintro c _ rfl hc
    rw [H.comp i j _ x y _ hx h hc v]
  exact key _ _ (p1bz7C_eq (p := ⟨i, x⟩) (q := ⟨j, y⟩) h).symm
    (p1bz7C_rel (D := D) (In := In) (h322 := h322) ⟨j, y⟩)

/-- **`P1BtZero` from fibre transitions at the points off `Ψ_sm`**, with the explicit
coordinates `p1bz7T`, `p1bz7Ti`. -/
theorem p1bz7_zero (H : P1Bz7Coc D In h322 B g) :
    P1BtZero D In h322 B g (p1bz7T H) (p1bz7Ti H) where
  inv i x hx v := (p1bz7_Ti_T H hx rfl v).trans (H.refl i x hx v)
  proj i x j y h hx v := by rw [p1bz7_Ti_T H hx h, p1bz7_T_t H hx h]
  sec i x j y h hx := by rw [← H.sec i j x y hx h, p1bz7_T_t H hx h]

/-- **Conversely, `P1BtZero` gives fibre transitions** `t_{ij}(x, y) = T⁻¹_j(y) T_i(x)`. -/
def p1bz7_coc_of_zero {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] X} {Ti : ∀ i (x : (ΨB i).O), X →L[ℝ] (B i).rep.L x}
    (H : P1BtZero D In h322 B g T Ti) : P1Bz7Coc D In h322 B g where
  t i j x y := (Ti j y).comp (T i x)
  refl i x hx v := H.inv i x hx v
  comp i j k x y z hx h h' v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [H.proj i x j y h hx]
  sec i j x y hx h := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [H.sec i x j y h hx, H.inv j y ((p1btZ_iff h).1 hx)]

end Zero

/-! ## 2. Realisations by forms and geometric maps -/

section Real

variable (D In h322 B g) in
/-- **A realisation of the fibres by `(0,1)`-forms**: `Rep i x v ξ` says that `v ∈ L_i(x)`
represents the form `ξ` on the domain of `Ψ_i(x)`; every vector represents a form, a form is
represented by at most one vector, and `g_i(x)` represents `∂̄_J` of the stable map `Ψ_i(x)`. -/
structure P1Bz7Real where
  Rep : ∀ i (x : (ΨB i).O), (B i).rep.L x → Form E2 (p1bz7Ob D i x).dom → Prop
  ex : ∀ i x v, ∃ ξ, Rep i x v ξ
  uniq : ∀ i x v w ξ, Rep i x v ξ → Rep i x w ξ → v = w
  sec : ∀ i x, Rep i x (g i x) ((p1bz7Ob D i x).dbar jStd)

namespace P1Bz7Real

variable (R : P1Bz7Real D In h322 B g)

/-- **`t : L_i(x) → L_j(y)` is geometric**: if `v` represents `ξ`, then `t v` represents the form
`ξ ∘ T(f⁻¹)` on `Ψ_j(y)`, for every isomorphism `f : Ψ_i(x) ≅ Ψ_j(y)`. -/
def Geo {i j : P1GIdx nN nT nC} (x : (ΨB i).O) (y : (ΨB j).O)
    (t : (B i).rep.L x → (B j).rep.L y) : Prop :=
  ∀ (f : StableMap.Iso (p1bz7Ob D i x) (p1bz7Ob D j y)) (v : (B i).rep.L x)
    (ξ : Form E2 (p1bz7Ob D i x).dom), R.Rep i x v ξ → R.Rep j y (t v) (f.symm.φ.pullbackForm ξ)

variable {R}

/-- **Geometric maps between isomorphic points are unique.** -/
theorem geo_unique {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O}
    {t t' : (B i).rep.L x → (B j).rep.L y} (h : MBRel (ΨB) i x j y) (ht : R.Geo x y t)
    (ht' : R.Geo x y t') (v : (B i).rep.L x) : t v = t' v := by
  obtain ⟨f⟩ := (p1bt_rel_iff x y).1 h
  obtain ⟨ξ, hξ⟩ := R.ex i x v
  exact R.uniq j y _ _ _ (ht f v ξ hξ) (ht' f v ξ hξ)

/-- **The identity is geometric** (`Ψ_i(x)` has only the identity as automorphism). -/
theorem geo_refl (i : P1GIdx nN nT nC) (x : (ΨB i).O) : R.Geo x x (fun v => v) := by
  intro f v ξ h
  obtain rfl := p1g2_haut D _ (p1g2Psi D i |>.obj x).2 f
  rw [NodalSurface.Iso.pullbackForm_of_eq_id _ fun _ => rfl]
  exact h

/-- **Geometric maps compose.** -/
theorem geo_comp {i j k : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O} {z : (ΨB k).O}
    {t : (B i).rep.L x → (B j).rep.L y} {t' : (B j).rep.L y → (B k).rep.L z}
    (h : MBRel (ΨB) i x j y) (ht : R.Geo x y t) (ht' : R.Geo y z t') :
    R.Geo x z fun v => t' (t v) := by
  intro f v ξ hξ
  obtain ⟨f₁⟩ := (p1bt_rel_iff x y).1 h
  have h2 := ht' (f₁.symm.trans f) (t v) _ (ht f₁ v ξ hξ)
  rw [← pullbackForm_trans_symm'] at h2
  have e : (f₁.trans (f₁.symm.trans f)).symm.φ.pullbackForm ξ = f.symm.φ.pullbackForm ξ := by
    have e' : ((f₁.trans (f₁.symm.trans f)).trans f.symm) = StableMap.Iso.refl _ :=
      p1g2_haut D _ (p1g2Psi D i |>.obj x).2 _
    have e2 := pullbackForm_trans_symm' (f₁.trans (f₁.symm.trans f)) f.symm ξ
    rw [e'] at e2
    have e3 : (StableMap.Iso.refl (p1bz7Ob D i x)).symm.φ.pullbackForm ξ = ξ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
    rw [e3] at e2
    have e4 := congrArg (fun ζ => f.symm.φ.pullbackForm ζ) e2
    exact (pullbackForm_symm_trans f _).symm.trans e4.symm
  rwa [e] at h2

/-- **Geometric maps carry the Cauchy–Riemann section to the Cauchy–Riemann section.** -/
theorem geo_sec {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O}
    {t : (B i).rep.L x → (B j).rep.L y} (h : MBRel (ΨB) i x j y) (ht : R.Geo x y t) :
    t (g i x) = g j y := by
  obtain ⟨f⟩ := (p1bt_rel_iff x y).1 h
  have h1 := ht f _ _ (R.sec i x)
  rw [f.symm.pullbackForm_dbar jStd] at h1
  exact R.uniq j y _ _ _ h1 (R.sec j y)

/-- **Geometric maps commute with the complex structures** which represent `ξ ↦ ξ ∘ j`: the
isomorphisms of domains are holomorphic. -/
theorem geo_cx {J : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x}
    (hJ : ∀ i x v ξ, R.Rep i x v ξ →
      R.Rep i x (J i x v) fun p => (ξ p).comp ((p1bz7Ob D i x).dom.j.J p))
    {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O}
    {t : (B i).rep.L x → (B j).rep.L y} (h : MBRel (ΨB) i x j y) (ht : R.Geo x y t)
    (v : (B i).rep.L x) : t (J i x v) = J j y (t v) := by
  obtain ⟨f⟩ := (p1bt_rel_iff x y).1 h
  obtain ⟨ξ, hξ⟩ := R.ex i x v
  have h1 := ht f _ _ (hJ i x v ξ hξ)
  have h2 := hJ j y _ _ (ht f v ξ hξ)
  have e : f.symm.φ.pullbackForm (fun p => (ξ p).comp ((p1bz7Ob D i x).dom.j.J p)) =
      fun p => (f.symm.φ.pullbackForm ξ p).comp ((p1bz7Ob D j y).dom.j.J p) := by
    funext p
    ext1 w
    simp only [NodalSurface.Iso.pullbackForm, ContinuousLinearMap.comp_apply, f.symm.φ.T_j]
  rw [e] at h1
  exact R.uniq j y _ _ _ h1 h2

end P1Bz7Real

variable (R : P1Bz7Real D In h322 B g)

/-- **Fibre transitions at the points off `Ψ_sm` from the pull-back of forms**: if between any two
isomorphic points of `p1btZ` there is a continuous geometric map, these maps satisfy the cocycle
identity and carry `g_i` to `g_j`. -/
def p1bz7_coc_of_geo (H : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y →
    ∃ t : (B i).rep.L x →L[ℝ] (B j).rep.L y, R.Geo x y t) : P1Bz7Coc D In h322 B g := by
  classical
  exact
  { t := fun i j x y => if h : ZB i x ∧ MBRel (ΨB) i x j y then (H i j x y h.1 h.2).choose else 0
    refl := fun i x hx v => by
      have h : ZB i x ∧ MBRel (ΨB) i x i x := ⟨hx, rfl⟩
      rw [dif_pos h]
      exact P1Bz7Real.geo_unique h.2 (H i i x x h.1 h.2).choose_spec (P1Bz7Real.geo_refl i x) v
    comp := fun i j k x y z hx h h' v => by
      have hy := (p1btZ_iff h).1 hx
      rw [dif_pos ⟨hy, h'⟩, dif_pos ⟨hx, h⟩, dif_pos ⟨hx, h.trans h'⟩]
      exact P1Bz7Real.geo_unique (h.trans h')
        (P1Bz7Real.geo_comp h (H i j x y hx h).choose_spec (H j k y z hy h').choose_spec)
        (H i k x z hx (h.trans h')).choose_spec v
    sec := fun i j x y hx h => by
      rw [dif_pos ⟨hx, h⟩]
      exact P1Bz7Real.geo_sec h (H i j x y hx h).choose_spec }

theorem p1bz7_coc_geo (H : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y →
    ∃ t : (B i).rep.L x →L[ℝ] (B j).rep.L y, R.Geo x y t) {i j} {x : (ΨB i).O} {y : (ΨB j).O}
    (hx : ZB i x) (h : MBRel (ΨB) i x j y) : R.Geo x y ((p1bz7_coc_of_geo R H).t i j x y) := by
  classical
  change R.Geo x y (if h : ZB i x ∧ MBRel (ΨB) i x j y then (H i j x y h.1 h.2).choose else 0 :
    (B i).rep.L x →L[ℝ] (B j).rep.L y)
  rw [dif_pos ⟨hx, h⟩]
  exact (H i j x y hx h).choose_spec

/-! ## 3. The whole cocycle -/

variable {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (B i).rep.L x}

variable (Φ Φi) in
/-- **The fibre charts are geometric**: at isomorphic `x ∈ Ψ_i`, `z ∈ Ψ_sm` the maps
`Φ⁻¹_sm(z) Φ_i(x)` and `Φ⁻¹_i(x) Φ_sm(z)` are the pull-back of forms. -/
structure P1Bz7ChGeo : Prop where
  out : ∀ i (x : (ΨB i).O) z, MBRel (ΨB) i x .sm z → R.Geo x z fun v => Φi .sm z (Φ i x v)
  into : ∀ i (x : (ΨB i).O) z, MBRel (ΨB) i x .sm z → R.Geo z x fun v => Φi i x (Φ .sm z v)

variable {R}

/-- `Φ⁻¹_j(y) Φ_i(x)` is geometric at isomorphic points which are isomorphic to an object of
`Ψ_sm`. -/
theorem p1bz7_ch_geo (HF : P1BtFib D In h322 B g Φ Φi) (HG : P1Bz7ChGeo R Φ Φi)
    {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O} (h : MBRel (ΨB) i x j y)
    (hx : ¬ ZB i x) : R.Geo x y fun v => Φi j y (Φ i x v) := by
  obtain ⟨z, hz⟩ := p1bt_exists_sm hx
  have h1 := P1Bz7Real.geo_comp hz (HG.out i x z hz) (HG.into j y z (h.symm.trans hz))
  have e : (fun v => Φi j y (Φ .sm z (Φi .sm z (Φ i x v)))) = fun v => Φi j y (Φ i x v) :=
    funext fun v => by rw [HF.inv₂ .sm z (p1btZ_sm z)]
  rwa [e] at h1

variable {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] X}
  {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (B i).rep.L x}

/-- **The whole cocycle `p1bu1T` is the pull-back of forms**, if the fibre charts are and the
coordinates at the points off `Ψ_sm` give geometric maps `T⁻¹_j(y) T_i(x)`. -/
theorem p1bz7_T_geo (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    (HG : P1Bz7ChGeo R Φ Φi)
    (HT : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y → R.Geo x y fun v => Ti j y (T i x v))
    {i j : P1GIdx nN nT nC} {x : (ΨB i).O} {y : (ΨB j).O} (h : MBRel (ΨB) i x j y) :
    R.Geo x y ((p1bu1T HF HZ).T i j x y) := by
  by_cases hx : ZB i x
  · have e : (fun v => Ti j y (T i x v)) = (p1bu1T HF HZ).T i j x y :=
      funext fun v => (p1bu1T_zero HF HZ h hx v).symm
    rw [← e]
    exact HT i j x y hx h
  · have e : (fun v => Φi j y (Φ i x v)) = (p1bu1T HF HZ).T i j x y :=
      funext fun v => (p1bu1T_sm HF HZ h hx v).symm
    rw [← e]
    exact p1bz7_ch_geo HF HG h hx

/-- **The cocycle is complex linear for the complex structures which represent `ξ ↦ ξ ∘ j`**, at
all points, those with a node included. -/
theorem p1bz7_cxFor (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    (HG : P1Bz7ChGeo R Φ Φi)
    (HT : ∀ i j x y, ZB i x → MBRel (ΨB) i x j y → R.Geo x y fun v => Ti j y (T i x v))
    {J : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x}
    (hJ2 : ∀ i x v, J i x (J i x v) = -v)
    (hJ : ∀ i x v ξ, R.Rep i x v ξ →
      R.Rep i x (J i x v) fun p => (ξ p).comp ((p1bz7Ob D i x).dom.j.J p)) :
    P1Bu1CxFor J (p1bu1T HF HZ) :=
  ⟨hJ2, fun _ _ _ _ h v => P1Bz7Real.geo_cx hJ h (p1bz7_T_geo HF HZ HG HT h) v⟩

end Real

end GWMemoir
