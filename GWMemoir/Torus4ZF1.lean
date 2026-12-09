import GWMemoir.Torus4ZT3

/-!
# The fibre identification `T4zBCoords` from fibre charts over `a ≠ 0` and fibre data over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39), with Lemma 3.17 and Theorem 2.55 for the fibres, on the charts of
`GWMemoir.Torus4ZB4`: the smooth chart `none` and the nodal charts `some (s, j)`.

`T4zBCoords` asks for one coordinate space `W` for all fibres.  Here `W = F₀ × X`:

* over `a ≠ 0` a nodal fibre goes to `F₀`, the fibre of the smooth chart, through a fibre chart
  `Φ(p) : L_{s,j}(p) → F₀` with inverse `Φ⁻¹(p)` (the fibre part `Φ̂(a)` of the chart map);
* over `a = 0` it goes to `X` through maps `T(p) : L_{s,j}(p) → X` with left inverses (for a
  common-atlas family, the identity of the blocks, `GWMemoir.Torus4ZF2`);
* the smooth fibre goes to `F₀` by the identity.

Isomorphic objects of two nodal charts are both over `a = 0` or both over `a ≠ 0`, and over
`a = 0` they belong to one splitting (`t4zf_zero_iff`, `t4zf_split_eq`); so the two kinds of
coordinates never meet.

* `T4zFibCharts`: the fibre charts over `a ≠ 0`: `Φ(p)` and `Φ⁻¹(p)` inverse to each other, the
  sections `fGlue` and `Dξ` matched, and the map `k ↦ (θ(p k), Φ(p k) k)` a local strong bundle
  isomorphism along a chart map `θ` near every point (`T4zfN`); and the compatibility with `T`
  between the charts of one splitting (`T4zfU`).
* `T4zfZero`: over `a = 0`, `T` has left inverses fixing the images at isomorphic objects and
  matching the sections `fGlue`; `T4zfSame`: between the charts `(s, j)`, `(s, j')` the map
  which is the identity through `T` is a local strong bundle isomorphism.
* **`t4zf_coords`**: `T4zBCoords` from `T4gNodeChart`, `T4zFibCharts`, `T4zfZero` and
  `T4zfSame`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Z

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))

local notation "ΨZ" => t4zbΨ L hsq hskew As δs h0s hmonos c hL h322
local notation "DZ" => t4zbD L hsq hskew As δs h0s hmonos c hL h322
local notation "GZ" => t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322
local notation "F0" => t4zbF L hsq As δs h0s hmonos c none

/-! ## 1. Isomorphic objects of the charts -/

variable {L hsq hskew As Gs δs h0s hmonos c hL h322}

/-- **A point of a nodal chart isomorphic to a point of the smooth chart is over `a ≠ 0`.** -/
theorem t4zf_ne_of_sm {s : Fin 3} {j : Fin N} {x : (ΨZ (some (s, j))).O} {z : (ΨZ none).O}
    (h : MBRel (ΨZ) (some (s, j)) x none z) : x.down.1.1 ≠ 0 := by
  obtain ⟨f⟩ := (t4zt_rel_iff x z).1 h
  exact t4g_ne_zero_of_iso_sm f

/-- **Isomorphic points of two nodal charts are both over `a = 0` or both over `a ≠ 0`.** -/
theorem t4zf_zero_iff {s s' : Fin 3} {j j' : Fin N} {x : (ΨZ (some (s, j))).O}
    {y : (ΨZ (some (s', j'))).O} (h : MBRel (ΨZ) (some (s, j)) x (some (s', j')) y) :
    x.down.1.1 = 0 ↔ y.down.1.1 = 0 := by
  obtain ⟨f⟩ := (t4zt_rel_iff x y).1 h
  constructor
  · intro hx
    by_contra hy
    exact t4g_obj_nodes_zero hx (t4g_iso_nodes_empty f.symm.φ (t4g_obj_nodes_ne hy))
  · intro hy
    by_contra hx
    exact t4g_obj_nodes_zero hy (t4g_iso_nodes_empty f.φ (t4g_obj_nodes_ne hx))

/-- **Isomorphic points of two nodal charts over `a = 0` belong to one splitting.** -/
theorem t4zf_split_eq {s s' : Fin 3} {j j' : Fin N} {x : (ΨZ (some (s, j))).O}
    {y : (ΨZ (some (s', j'))).O} (h : MBRel (ΨZ) (some (s, j)) x (some (s', j')) y)
    (hx : x.down.1.1 = 0) : s = s' := by
  by_contra hss
  obtain ⟨f⟩ := (t4zt_rel_iff x y).1 h
  exact (t4g_ne_zero_of_iso_nn hss f).1 hx

/-! ## 2. The coordinates `W = F₀ × X` -/

variable (L hsq hskew As δs h0s hmonos c hL h322) in
/-- A nodal point over `a = 0`. -/
def t4zfZ : ∀ i, (ΨZ i).O → Prop
  | none, _ => False
  | some _, x => x.down.1.1 = 0

local notation "ZZ" => t4zfZ L hsq hskew As δs h0s hmonos c hL h322

lemma t4zfZ_none (x : (ΨZ none).O) : ¬ ZZ none x := id

/-- **Isomorphic points are both nodal over `a = 0` or both not.** -/
theorem t4zfZ_iff {i j} {x : (ΨZ i).O} {y : (ΨZ j).O} (h : MBRel (ΨZ) i x j y) :
    ZZ i x ↔ ZZ j y := by
  rcases i with _ | ⟨s, j₁⟩ <;> rcases j with _ | ⟨s', j₂⟩
  · exact Iff.rfl
  · exact ⟨False.elim, fun hy => t4zf_ne_of_sm h.symm hy⟩
  · exact ⟨fun hx => t4zf_ne_of_sm h hx, False.elim⟩
  · exact t4zf_zero_iff h

/-- **A point which is not nodal over `a = 0` is isomorphic to a point of the smooth chart.** -/
theorem t4zf_exists_sm (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j) {i}
    {x : (ΨZ i).O} (hx : ¬ ZZ i x) : ∃ z, MBRel (ΨZ) i x none z := by
  rcases i with _ | ⟨s, j⟩
  · exact ⟨x, rfl⟩
  · obtain ⟨τ, g, hch⟩ := HN s j
    exact ⟨τ x, (t4zt_rel_iff x (τ x)).2 (hch.iso x hx)⟩

variable {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

open scoped Classical in
/-- **The coordinates** `e_i(x) : L_i(x) → F₀ × X`: `T(x)` into `X` at the nodal points over
`a = 0`, `Φ(x)` into `F₀` elsewhere. -/
def t4zfE (Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0)
    (T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X) (i) (x : (ΨZ i).O) :
    (DZ i).rep.L x →L[ℝ] F0 × X :=
  if ZZ i x then (ContinuousLinearMap.inr ℝ F0 X).comp (T i x)
  else (ContinuousLinearMap.inl ℝ F0 X).comp (Φ i x)

open scoped Classical in
/-- **The inverse coordinates** `r_i(x) : F₀ × X → L_i(x)`. -/
def t4zfR (Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x)
    (Ti : ∀ i (x : (ΨZ i).O), X →L[ℝ] (DZ i).rep.L x) (i) (x : (ΨZ i).O) :
    F0 × X →L[ℝ] (DZ i).rep.L x :=
  if ZZ i x then (Ti i x).comp (ContinuousLinearMap.snd ℝ F0 X)
  else (Φi i x).comp (ContinuousLinearMap.fst ℝ F0 X)

lemma t4zfE_of {Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0}
    {T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X} {i} {x : (ΨZ i).O} (h : ZZ i x)
    (v : (DZ i).rep.L x) : t4zfE Φ T i x v = (0, T i x v) := by
  classical
  simp only [t4zfE, if_pos h]; rfl

lemma t4zfE_not {Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0}
    {T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X} {i} {x : (ΨZ i).O} (h : ¬ ZZ i x)
    (v : (DZ i).rep.L x) : t4zfE Φ T i x v = (Φ i x v, 0) := by
  classical
  simp only [t4zfE, if_neg h]; rfl

lemma t4zfR_of {Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x}
    {Ti : ∀ i (x : (ΨZ i).O), X →L[ℝ] (DZ i).rep.L x} {i} {x : (ΨZ i).O} (h : ZZ i x)
    (w : F0 × X) : t4zfR Φi Ti i x w = Ti i x w.2 := by
  classical
  simp only [t4zfR, if_pos h]; rfl

lemma t4zfR_not {Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x}
    {Ti : ∀ i (x : (ΨZ i).O), X →L[ℝ] (DZ i).rep.L x} {i} {x : (ΨZ i).O} (h : ¬ ZZ i x)
    (w : F0 × X) : t4zfR Φi Ti i x w = Φi i x w.1 := by
  classical
  simp only [t4zfR, if_neg h]; rfl

/-- The bundle map `k ↦ (θ(p k), Φ⁻¹_{sm}(θ(p k)) Φ(p k) k)` from a nodal chart to the smooth
chart. -/
def t4zfNMap (Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0)
    (Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x) (s : Fin 3) (j : Fin N)
    (θ : (ΨZ (some (s, j))).O → (ΨZ none).O) (k : (DZ (some (s, j))).K) : (DZ none).K :=
  (DZ none).lift (θ ((DZ (some (s, j))).p k))
    (Φi none _ (Φ (some (s, j)) _ ((DZ (some (s, j))).fiber _ ⟨k, rfl⟩)))

/-! ## 3. The hypotheses -/

variable (L hsq hskew As Gs δs h0s hmonos c hL h322)

/-- **(N) The fibre chart is a local strong bundle isomorphism**: near every point of a nodal
chart isomorphic to a point of the smooth chart, `k ↦ (θ(p k), Φ(p k) k)` is a local strong bundle
isomorphism along a chart map `θ` into the smooth chart. -/
def T4zfN (Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0)
    (Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x) : Prop :=
  ∀ s j x z, MBRel (ΨZ) (some (s, j)) x none z →
    ∃ (V : Set (ΨZ (some (s, j))).O) (V' : Set (ΨZ none).O)
      (θ : (ΨZ (some (s, j))).O → (ΨZ none).O),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, MBRel (ΨZ) (some (s, j)) y none (θ y)) ∧
        MBLocIso (DZ (some (s, j))).B (DZ none).B θ (t4zfNMap Φ Φi s j θ) V V'

/-- **(U) The fibre charts of one splitting agree through `T`**: for isomorphic points `x`, `y` of
the charts `(s, j)`, `(s, j')` over `a ≠ 0`, `T(y) Φ⁻¹(y) Φ(x) = T(x)`. -/
def T4zfU (Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0)
    (Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x)
    (T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X) : Prop :=
  ∀ s j j' x y, MBRel (ΨZ) (some (s, j)) x (some (s, j')) y → x.down.1.1 ≠ 0 →
    ∀ v, T (some (s, j')) y (Φi (some (s, j')) y (Φ (some (s, j)) x v)) = T (some (s, j)) x v

/-- **The fibre charts** (memoir Lemma 3.17 with Theorem 2.55 for the fibres): maps
`Φ(x) : L_i(x) → F₀`, `Φ⁻¹(x) : F₀ → L_i(x)`, the identity on the smooth chart, inverse to each
other over `a ≠ 0` on the nodal charts, carrying the section `fGlue` to `Dξ` at isomorphic
objects, with (N) and (U). -/
def T4zFibCharts (T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X) : Prop :=
  ∃ (Φ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0)
    (Φi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x),
    (∀ x v, Φ none x v = (v : F0)) ∧ (∀ x w, (Φi none x w : F0) = w) ∧
    (∀ s j x, x.down.1.1 ≠ 0 → ∀ v, Φi (some (s, j)) x (Φ (some (s, j)) x v) = v) ∧
    (∀ s j x, x.down.1.1 ≠ 0 → ∀ w, Φ (some (s, j)) x (Φi (some (s, j)) x w) = w) ∧
    (∀ s j x z, MBRel (ΨZ) (some (s, j)) x none z →
      Φ (some (s, j)) x (GZ (some (s, j)) x) = (GZ none z : F0)) ∧
    T4zfN L hsq hskew As δs h0s hmonos c hL h322 Φ Φi ∧
    T4zfU L hsq hskew As δs h0s hmonos c hL h322 Φ Φi T

/-- **The fibres over `a = 0`**: `T(x)` has the left inverse `T⁻¹(x)`, `T(y) T⁻¹(y)` fixes the
image of `T(x)`, and `T` matches the sections `fGlue`, at isomorphic points `x`, `y` of the charts
`(s, j)`, `(s, j')`. -/
def T4zfZero (T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (ΨZ i).O), X →L[ℝ] (DZ i).rep.L x) : Prop :=
  (∀ s j x, x.down.1.1 = 0 → ∀ v, Ti (some (s, j)) x (T (some (s, j)) x v) = v) ∧
  (∀ s j j' x y, MBRel (ΨZ) (some (s, j)) x (some (s, j')) y → x.down.1.1 = 0 →
    ∀ v, T (some (s, j')) y (Ti (some (s, j')) y (T (some (s, j)) x v)) = T (some (s, j)) x v) ∧
  (∀ s j j' x y, MBRel (ΨZ) (some (s, j)) x (some (s, j')) y → x.down.1.1 = 0 →
    T (some (s, j)) x (GZ (some (s, j)) x) = T (some (s, j')) y (GZ (some (s, j')) y))

/-- **(Tr) The charts of one splitting**: near every point `x` of `(s, j)` isomorphic to a point
of `(s, j')` there is a chart map `θ`, along which every map `Θ` of the total spaces covering `θ`
and equal to the identity through `T` is a local strong bundle isomorphism. -/
def T4zfSame (T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X) : Prop :=
  ∀ s j j' x y, MBRel (ΨZ) (some (s, j)) x (some (s, j')) y →
    ∃ (V : Set (ΨZ (some (s, j))).O) (V' : Set (ΨZ (some (s, j'))).O)
      (θ : (ΨZ (some (s, j))).O → (ΨZ (some (s, j'))).O),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, MBRel (ΨZ) (some (s, j)) y (some (s, j')) (θ y)) ∧
      ∀ Θ : (DZ (some (s, j))).K → (DZ (some (s, j'))).K,
        (∀ k, (DZ (some (s, j))).p k ∈ V →
          (DZ (some (s, j'))).p (Θ k) = θ ((DZ (some (s, j))).p k) ∧
          T (some (s, j')) _ ((DZ (some (s, j'))).fiber _ ⟨Θ k, rfl⟩) =
            T (some (s, j)) _ ((DZ (some (s, j))).fiber _ ⟨k, rfl⟩)) →
        MBLocIso (DZ (some (s, j))).B (DZ (some (s, j'))).B θ Θ V V'

/-! ## 4. `T4zBCoords` -/

variable {L hsq hskew As Gs δs h0s hmonos c hL h322}

lemma t4zf_fiber_congr {i} (T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X) (k : (DZ i).K)
    {y : (ΨZ i).O} (hk : (DZ i).p k = y) :
    T i _ ((DZ i).fiber _ ⟨k, rfl⟩) = T i y ((DZ i).fiber y ⟨k, hk⟩) := by
  subst hk; rfl

variable (Gs) in
/-- **`T4zBCoords` from the fibre charts over `a ≠ 0` and the fibre data over `a = 0`**: given
the chart maps `T4gNodeChart`, the fibre charts `T4zFibCharts`, the fibre data `T4zfZero` and the
charts of one splitting `T4zfSame`, the coordinates `F₀ × X` of `t4zfE`, `t4zfR` satisfy
`T4zBCoords`. -/
theorem t4zf_coords (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    {T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (ΨZ i).O), X →L[ℝ] (DZ i).rep.L x}
    (HC : T4zFibCharts L hsq hskew As Gs δs h0s hmonos c hL h322 T)
    (HZ : T4zfZero L hsq hskew As Gs δs h0s hmonos c hL h322 T Ti)
    (HS : T4zfSame L hsq hskew As δs h0s hmonos c hL h322 T) :
    T4zBCoords L hsq hskew As Gs δs h0s hmonos c hL h322 := by
  obtain ⟨Φ, Φi, hΦ0, hΦi0, hinv1, hinv2, hsec, hN, hU⟩ := HC
  obtain ⟨hTT, hproj0, hsec0⟩ := HZ
  have hG := t4zb_hG L hsq hskew As δs h0s hmonos c hL h322
  have hΦΦi : ∀ i (x : (ΨZ i).O), ¬ ZZ i x → ∀ w, Φ i x (Φi i x w) = w := by
    rintro (_ | ⟨s, j⟩) x hx w
    · rw [hΦ0, hΦi0]
    · exact hinv2 s j x hx w
  have hre : ∀ i x v, t4zfR Φi Ti i x (t4zfE Φ T i x v) = v := by
    intro i x v
    by_cases hx : ZZ i x
    · rw [t4zfE_of hx, t4zfR_of hx]
      rcases i with _ | ⟨s, j⟩
      · exact hx.elim
      · exact hTT s j x hx v
    · rw [t4zfE_not hx, t4zfR_not hx]
      rcases i with _ | ⟨s, j⟩
      · exact Subtype.ext ((hΦi0 x _).trans (hΦ0 x v))
      · exact hinv1 s j x hx v
  have hproj : ∀ i x j y, MBRel (ΨZ) i x j y → ∀ v,
      t4zfE Φ T j y (t4zfR Φi Ti j y (t4zfE Φ T i x v)) = t4zfE Φ T i x v := by
    intro i x j y hxy v
    by_cases hx : ZZ i x
    · have hy := (t4zfZ_iff hxy).1 hx
      rw [t4zfE_of hx, t4zfR_of hy, t4zfE_of hy]
      rcases i with _ | ⟨s, j₁⟩
      · exact hx.elim
      rcases j with _ | ⟨s', j₂⟩
      · exact hy.elim
      obtain rfl := t4zf_split_eq hxy hx
      rw [hproj0 s j₁ j₂ x y hxy hx v]
    · have hy : ¬ ZZ j y := fun h => hx ((t4zfZ_iff hxy).2 h)
      rw [t4zfE_not hx, t4zfR_not hy, t4zfE_not hy, hΦΦi j y hy]
  have hsm : ∀ i (x : (ΨZ i).O) z, MBRel (ΨZ) i x none z →
      Φ i x (GZ i x) = (GZ none z : F0) := by
    rintro (_ | ⟨s, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (hG none) h
      exact hΦ0 x _
    · exact hsec s j x z h
  have hsec' : ∀ i x j y, MBRel (ΨZ) i x j y →
      t4zfE Φ T i x (GZ i x) = t4zfE Φ T j y (GZ j y) := by
    intro i x j y hxy
    by_cases hx : ZZ i x
    · have hy := (t4zfZ_iff hxy).1 hx
      rw [t4zfE_of hx, t4zfE_of hy]
      rcases i with _ | ⟨s, j₁⟩
      · exact hx.elim
      rcases j with _ | ⟨s', j₂⟩
      · exact hy.elim
      obtain rfl := t4zf_split_eq hxy hx
      rw [hsec0 s j₁ j₂ x y hxy hx]
    · have hy : ¬ ZZ j y := fun h => hx ((t4zfZ_iff hxy).2 h)
      obtain ⟨z, hz⟩ := t4zf_exists_sm HN hx
      rw [t4zfE_not hx, t4zfE_not hy, hsm i x z hz, hsm j y z (hxy.symm.trans hz)]
  refine ⟨F0 × X, inferInstance, inferInstance, t4zfE Φ T, t4zfR Φi Ti, hre, hproj, hsec', ?_, ?_⟩
  · intro s j x z hxz
    obtain ⟨V, V', θ, hV, hx, hrel, hl⟩ := hN s j x z hxz
    refine ⟨V, V', θ, hV, hx, hrel, hl.congr (fun _ _ => rfl) fun k hk => ?_⟩
    have ha : ¬ ZZ (some (s, j)) ((DZ (some (s, j))).p k) := t4zf_ne_of_sm (hrel _ hk)
    simp only [t4zfNMap, mbCoordMap, t4zfE_not ha, t4zfR_not (t4zfZ_none _)]
  · intro s j j' x y hxy
    obtain ⟨V, V', θ, hV, hx, hrel, hΘ⟩ := HS s j j' x y hxy
    refine ⟨V, V', θ, hV, hx, hrel, hΘ _ fun k hk => ⟨p_mbCoordMap θ k, ?_⟩⟩
    have hrk := hrel _ hk
    rw [t4zf_fiber_congr T _ (p_mbCoordMap θ k)]
    have hf := gwIsoBun_fiber_lift (DZ (some (s, j'))) (θ ((DZ (some (s, j))).p k))
      (t4zfR Φi Ti _ _ (t4zfE Φ T _ _ ((DZ (some (s, j))).fiber _ ⟨k, rfl⟩)))
    refine (congrArg (T _ _) hf).trans ?_
    by_cases ha : ZZ (some (s, j)) ((DZ (some (s, j))).p k)
    · have hb := (t4zfZ_iff hrk).1 ha
      rw [t4zfE_of ha, t4zfR_of hb]
      exact hproj0 s j j' _ _ hrk ha _
    · have hb : ¬ ZZ (some (s, j')) (θ ((DZ (some (s, j))).p k)) :=
        fun h => ha ((t4zfZ_iff hrk).2 h)
      rw [t4zfE_not ha, t4zfR_not hb]
      exact hU s j j' _ _ hrk ha _

end Z

end GWMemoir
