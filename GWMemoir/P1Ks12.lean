import GWMemoir.P1Ks11
import GWMemoir.P1Hk7
import GWMemoir.P1Hs4

/-!
# Local comparison through a diffeomorphism of the sphere, at the maps without nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12, Theorem 5.7
(pp. 107, 164–169: the composition with smooth functions) and Theorem 3.13, for `Q = S²` with the
radial local addition.

Let `u`, `u' : S² → S²` be smooth and let `R(a, y, w) ∈ S²` be smooth in `(a, y, w)`, `a` in an open
set `Λ` of a vector space `V` of finite dimension.  For sections `ξ` of `u*TS²` the map

  `(a, ξ) ↦ ξ'`, `ex(u'(y), ξ'(y)) = R(a, y, ex(u(y), ξ(y)))`

is defined where `R(a, y, ex(u(y), ξ(y)))` is in the open hemisphere of `u'(y)` for all `y`, and it
is sc-smooth in `(a, ξ)`.  This is the argument of `GWMemoir.P1Hk6`, where the maps `R(a, y, ·)` are
Möbius maps.

* **`p1ks6_change`**: the sc-smooth map near `(a₀, ξ₀)`;
* **`p1ks_post`**: the case `R(a, y, w) = ψ(w)`: `ξ ↦ ξ'` with `ex_{u'}(ξ') = ψ ∘ ex_u(ξ)`;
* **`p1ks_loc_sm`**: for a diffeomorphism `ψ`, two charts `Ψ_u`, `Ψ_{u'}` at smooth centres are
  locally comparable through `ψ` at `(q, q')` whenever `Ψ_{u'}(q') ≅ ψ ∘ Ψ_u(q)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The pointwise data -/

/-- **The family of maps `w ↦ R(a, y, w)` of `S²` is smooth in `(a, y, w)`** for `a` in the open set
`Λ`. -/
structure P1ksFam {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : V → S2 → S2 → S2)
    (Λ : Set V) : Prop where
  isOpen : IsOpen Λ
  smooth : ∀ a ∈ Λ, ∀ y w : S2,
    ContMDiffAt ((𝓘(ℝ, V).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (V × S2) × S2 => R q.1.1 q.1.2 q.2) ((a, y), w)

section Pt

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (dec : (Fin 8 → ℝ) →L[ℝ] V)
  (R : V → S2 → S2 → S2) {Λ : Set V} (z : S2) (ε : ℝ) (u u' : sphere3.S → S2)
  (ρ : V → ℝ) (m : ℝ)

/-- The parameter `a` of a point of the coefficients. -/
def p1ks6A (P : P1nsPS) : V := dec (p1nsLamOf P)

/-- `ι u(y) + V`. -/
def p1ks6E (P : P1nsPS) : E3 := ((u (p1g14Y z ε P) : S2) : E3) + p1nsAOf P

/-- `⟪ι u(y), ι u(y) + V⟫`. -/
def p1ks6J (P : P1nsPS) : ℝ := inner ℝ ((u (p1g14Y z ε P) : S2) : E3) (p1ks6E z ε u P)

/-- **The target point** `R(a, y, N(ι u(y) + V))`. -/
def p1ks6T (P : P1nsPS) : S2 := R (p1ks6A dec P) (p1g14Y z ε P) (retr (p1ks6E z ε u P))

/-- The inner product `⟪u'(y), T⟫`, read through the chart at `u'(z)`. -/
def p1ks6I (P : P1nsPS) : ℝ :=
  inner ℝ (s2Inc (u' z) (p1g14Xu z ε u' P)) ((p1ks6T dec R z ε u P : S2) : E3)

/-- The factor of the coefficient after `χ(p)`. -/
def p1ks6Gt (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  ρ (p1ks6A dec P) * (p1nsRK (p1ks6J z ε u P) * (p1nsSig m (p1ks6I dec R z ε u u' P) *
    crd k (p1g6T (u' z) (p1g14Xu z ε u' P, ((p1ks6T dec R z ε u P : S2) : E3)))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1ks6G (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  chiP (p1nsPtOf P) * p1ks6Gt dec R z ε u u' ρ m k P

variable {dec R z ε u u' ρ m}

lemma contDiff_p1ks6A : ContDiff ℝ ∞ (p1ks6A dec) :=
  dec.contDiff.comp p1nsLamOf.contDiff

lemma contDiff_p1ks6E (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContDiff ℝ ∞ (p1ks6E z ε u) :=
  (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 2)).comp
    (hu.comp (contMDiff_p1g14Y z ε)))).add p1nsAOf.contDiff

lemma contDiff_p1ks6J (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContDiff ℝ ∞ (p1ks6J z ε u) :=
  (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 2)).comp
    (hu.comp (contMDiff_p1g14Y z ε)))).inner ℝ (contDiff_p1ks6E hu)

/-- **The target point is `C^∞`** for `a ∈ Λ` where `ι u(y) + V ≠ 0`. -/
theorem contMDiffAt_p1ks6T (hR : P1ksFam R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {P : P1nsPS}
    (ha : p1ks6A dec P ∈ Λ) (hE : p1ks6E z ε u P ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (p1ks6T dec R z ε u) P := by
  have h1 : ContMDiffAt 𝓘(ℝ, P1nsPS) (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) ∞
      (fun P => (p1ks6A dec P, p1g14Y z ε P)) P :=
    contDiff_p1ks6A.contMDiff.contMDiffAt.prodMk (contMDiff_p1g14Y z ε P)
  have h3 : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (fun P => retr (p1ks6E z ε u P)) P :=
    (ncM_contMDiffAt_retr hE).comp P (contDiff_p1ks6E hu).contMDiff.contMDiffAt
  exact ContMDiffAt.comp (I' := (𝓘(ℝ, V).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E2))
    (g := fun q : (V × S2) × S2 => R q.1.1 q.1.2 q.2)
    (f := fun P => ((p1ks6A dec P, p1g14Y z ε P), retr (p1ks6E z ε u P))) P
    (hR.smooth _ ha _ _) (h1.prodMk h3)

/-- **The factor after `χ(p)` is `C^∞`** where `u'(y)` lies in the chart at `u'(z)`. -/
theorem contDiffOn_p1ks6Gt (hR : P1ksFam R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1ks6Gt dec R z ε u u' ρ m k) (p1g14O z ε u') := by
  intro P hPO
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h1 : p1ks6A dec P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero contDiff_p1ks6A.continuous.continuousAt h1 _
  have hJ := (contDiff_p1ks6J (z := z) (ε := ε) hu).contDiffAt (x := P)
  by_cases h2 : p1ks6J z ε u P ∈ tsupport p1nsRK
  swap
  · have e := p1ns_eventually_zero hJ.continuousAt h2
      (fun P => p1nsSig m (p1ks6I dec R z ε u u' P) *
      crd k (p1g6T (u' z) (p1g14Xu z ε u' P, ((p1ks6T dec R z ε u P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1ks6Gt]
    rw [show p1nsRK (p1ks6J z ε u P') * _ = 0 from hP', mul_zero]
  have hE0 : p1ks6E z ε u P ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [show p1ks6J z ε u P = 0 by rw [p1ks6J, h0, inner_zero_right]] at this
    norm_num at this
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1ks6T dec R z ε u P : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P
      (contMDiffAt_p1ks6T hR hu (hρs h1) hE0)).contDiffAt
  have hX := contDiffAt_p1g14Xu hu' hPO
  have hIn : ContDiffAt ℝ ∞ (p1ks6I dec R z ε u u') P :=
    ((contDiff_s2Inc (u' z)).contDiffAt.comp P hX).inner ℝ hTc
  by_cases h3 : p1ks6I dec R z ε u u' P ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ns_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T (u' z) (p1g14Xu z ε u' P, ((p1ks6T dec R z ε u P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1ks6Gt, show p1nsSig m (p1ks6I dec R z ε u u' P') * _ = 0 from hP', mul_zero, mul_zero]
  have hI0 : p1ks6I dec R z ε u u' P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T (u' z)) (p1g14Xu z ε u' P, ((p1ks6T dec R z ε u P : S2) : E3)) :=
    contDiffAt_p1g6T (u' z) hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T (u' z) (p1g14Xu z ε u' P, ((p1ks6T dec R z ε u P : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1g14Xu z ε u' P, ((p1ks6T dec R z ε u P : S2) : E3))) P
      (hX.prodMk hTc)
  exact (hρ.comp contDiff_p1ks6A).contDiffAt.mul ((contDiff_p1nsRK.contDiffAt.comp P hJ).mul
    (((contDiff_p1nsSig m).contDiffAt.comp P hIn).mul ((crdL k).contDiff.contDiffAt.comp P hO)))

/-- **The coefficient is `C^∞`** when the discs of `z` lie in the chart of `S²` at `u'(z)`. -/
theorem contDiff_p1ks6G (hR : P1ksFam R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m)
    (hD : ∀ p ∈ KP, u' (sphere3.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u' z)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ks6G dec R z ε u u' ρ m k) :=
  s2_contDiff_mul_of_closed (K := p1nsPtOf ⁻¹' KP) (contDiff_chiP.comp p1nsPtOf.contDiff)
    (fun _ hP => chiP_eq_zero hP) (isClosed_KP.preimage p1nsPtOf.continuous)
    (isOpen_p1g14O hu'.continuous) (fun _ hP => hD _ hP) (contDiffOn_p1ks6Gt hR hu hu' hρ hρs hm k)

lemma p1ks6G_zero (k : Fin (Module.finrank ℝ E2)) : p1ks6G dec R z ε u u' ρ m k 0 = 0 := by
  rw [p1ks6G, map_zero, chiP_zero, zero_mul]

/-- **The coefficients** on an atlas of `sphere3` whose discs lie in the charts for `u'`. -/
def p1ks6Coef (dec : (Fin 8 → ℝ) →L[ℝ] V) (hR : P1ksFam R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hD : DiscsInChartsAt u' As) (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m) : P1nsCoef As 8 where
  g i k := p1ks6G dec R (As.center i) (As.ε i) u u' ρ m k
  cd i k := contDiff_p1ks6G hR hu hu' hρ hρs hm (hD i) k
  g0 _ k := p1ks6G_zero k

end Pt

/-! ## 2. The output blocks -/

section Rep

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {dec : (Fin 8 → ℝ) →L[ℝ] V}
  {R : V → S2 → S2 → S2} {Λ : Set V} {u u' : sphere3.S → S2}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- The target map `y ↦ R(a, y, ex(u(y), ξ(y)))`. -/
def p1ks6Tg (R : V → S2 → S2 → S2) (u : sphere3.S → S2) (a : V) (ξ : Section E2 sphere3)
    (y : S2) : S2 := R a y (ncM_localAddition.ex ⟨u y, ξ y⟩)

/-- **The output blocks represent `ξ' = ex_{u'}⁻¹ ∘ T`** in the atlas `As` read at `u'`. -/
theorem p1ks6_SB_isRep (hR : P1ksFam R Λ) (GB : GlueData (p1nsCst E3 As))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
    (hDu' : DiscsInChartsAt u' As) {ρ : V → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    {m : ℝ} (hm : 0 < m) {a : V} {ξ : Section E2 sphere3} {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hXl : dec (X.1 : Fin 8 → ℝ) = a)
    (hX1 : IsRep (A := p1nsCst E3 As) (fun y => incD (u y) (ξ y)) X.2.1) (hρ1 : ρ a = 1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((u' y : S2) : E3) ((p1ks6Tg R u a ξ y : S2) : E3)) :
    IsRep (A := reAtlasD u' As hDu') (p1g6Eta u' (p1ks6Tg R u a ξ))
      (p1nsSB GB δs h0s hmonos (p1ks6Coef dec hR hu hu' As hDu' hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [
    coeFn_p1nsSB GB δs h0s hmonos (p1ks6Coef dec hR hu hu' As hDu' hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l] with p hp h1p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set T := p1ks6Tg R u a ξ with hTdef
  change discCut p * p1ks6G dec R z ε u u' ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (u' y) (u' z) (u' y) (ncM_exInv (u' y) (T y)))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  have hpK : p ∈ KP := by
    by_contra hpK
    rw [chiP_eq_zero hpK] at hchi
    exact zero_ne_one hchi
  have hsrc : u' y ∈ (extChartAt 𝓘(ℝ, E2) (u' z)).source := hDu' i p hpK
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nsLamOf P = (X.1 : Fin 8 → ℝ) := by
    funext j
    change (X.1 : Fin 8 → ℝ) j * chiP p = _
    rw [hchi, mul_one]
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = incD (u y) (ξ y) := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hY : p1g14Y z ε P = y := by
    unfold p1g14Y; rw [hpt]; rfl
  have hA : p1ks6A dec P = a := by
    unfold p1ks6A; rw [hlam, hXl]
  have hE : p1ks6E z ε u P = ((u y : S2) : E3) + incD (u y) (ξ y) := by
    unfold p1ks6E; rw [hY, hAv]
  have hJ : p1ks6J z ε u P = 1 := by
    unfold p1ks6J; rw [hE, hY]; exact ncM_inner_lift _ _
  have hT : p1ks6T dec R z ε u P = T y := by
    unfold p1ks6T; rw [hE, hA, hY]; rfl
  have hX : p1g14Xu z ε u' P = extChartAt 𝓘(ℝ, E2) (u' z) (u' y) := by
    unfold p1g14Xu; rw [hY]
  have hIn : p1ks6I dec R z ε u u' P = inner ℝ ((u' y : S2) : E3) ((T y : S2) : E3) := by
    unfold p1ks6I; rw [hX, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : T y ∈ ncM_hemi (u' y) := by
    change 0 < inner ℝ ((u' y : S2) : E3) ((T y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hInd : 2 * m ≤ p1ks6I dec R z ε u u' P := by rw [hIn]; exact hmar y
  unfold p1ks6G p1ks6Gt
  rw [hpt, hchi, hA, hρ1, hJ, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hX, hT,
    p1g6T_eq hsrc hhemi]
  ring

end Rep

/-! ## 3. The sc-smooth map -/

section Map

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : V → S2 → S2 → S2} {Λ : Set V} {u u' : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
  (hDu' : DiscsInChartsAt u' As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

set_option quotPrecheck false in
local notation "C₁" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "C₂" => p1g14C hu' As hDu' δs h0s hmonos

/-- The target map is continuous in `(a, v, y)`. -/
lemma p1ks6_continuousAt (hR : P1ksFam R Λ) {a : V} (ha : a ∈ Λ) (v : (C₁).W 0) (y : S2) :
    ContinuousAt (fun q : (V × (C₁).W 0) × S2 =>
      p1ks6Tg R u q.1.1 (p1g20Sec C₁ q.1.2) q.2) ((a, v), y) := by
  have h2 : Continuous fun q : (V × (C₁).W 0) × S2 =>
      (ncM_localAddition.ex ⟨u q.2, p1g20Sec C₁ q.1.2 q.2⟩ : S2) :=
    (p1g30_continuous_ex₂ (C := C₁)).comp
      (f := fun q : (V × (C₁).W 0) × S2 => (q.1.2, q.2)) (by fun_prop)
  have h3 : Continuous fun q : (V × (C₁).W 0) × S2 => ((q.1.1, q.2) : V × S2) := by fun_prop
  exact ContinuousAt.comp (g := fun q : (V × S2) × S2 => R q.1.1 q.1.2 q.2)
    (f := fun q : (V × (C₁).W 0) × S2 => ((q.1.1, q.2),
      (ncM_localAddition.ex ⟨u q.2, p1g20Sec C₁ q.1.2 q.2⟩ : S2)))
    (hR.smooth a ha y _).continuousAt (h3.continuousAt.prodMk h2.continuousAt)

/-- **The change of centre with a family of maps of the sphere** near `(a₀, v₀)`. -/
theorem p1ks6_change {enc : V →L[ℝ] (Fin 8 → ℝ)} {dec : (Fin 8 → ℝ) →L[ℝ] V}
    (hed : ∀ v, dec (enc v) = v) (hR : P1ksFam R Λ) {a₀ : V} (ha₀ : a₀ ∈ Λ) {v₀ : (C₁).W 0}
    (hh : ∀ y, p1ks6Tg R u a₀ (p1g20Sec C₁ v₀) y ∈ ncM_hemi (u' y)) :
    ∃ (G : Set (((ScBanach.const V).prod (C₁).W) 0))
      (F : ((ScBanach.const V).prod (C₁).W) 0 → (C₂).W 0),
      IsOpen G ∧ (a₀, v₀) ∈ G ∧ IsScSmooth G F ∧ ∀ q ∈ G, q.1 ∈ Λ ∧
        ∀ y, ncM_localAddition.ex ⟨u' y, p1g20Sec C₂ (F q) y⟩ =
          p1ks6Tg R u q.1 (p1g20Sec C₁ q.2) y := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the margin at the base point
  set f : (V × (C₁).W 0) × S2 → ℝ := fun q =>
    inner ℝ ((u' q.2 : S2) : E3) ((p1ks6Tg R u q.1.1 (p1g20Sec C₁ q.1.2) q.2 : S2) : E3) with hf
  have hfc : ∀ a ∈ Λ, ∀ v y, ContinuousAt f ((a, v), y) := fun a ha v y =>
    ((continuous_subtype_val.comp (hu'.continuous.comp continuous_snd)).continuousAt).inner
      (ContinuousAt.comp (g := ((↑) : S2 → E3)) continuous_subtype_val.continuousAt
        (p1ks6_continuousAt hu hDu δs h0s hmonos hR ha v y))
  have hfy : Continuous fun y : S2 => f ((a₀, v₀), y) := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := f) (f := fun y : S2 => ((a₀, v₀), y)) (hfc a₀ ha₀ v₀ y) (by fun_prop)
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hfy.continuousOn
  have hp : 0 < f ((a₀, v₀), y₀) := hh y₀
  set M := f ((a₀, v₀), y₀) with hM
  have hmin : ∀ y, M ≤ f ((a₀, v₀), y) := fun y => hy₀ (mem_univ y)
  set m := M / 4 with hm'
  have hm : 0 < m := by positivity
  -- the margin near the base point
  have hev : ∀ᶠ q : V × (C₁).W 0 in 𝓝 (a₀, v₀), ∀ y ∈ (univ : Set S2), 2 * m < f (q, y) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    exact (hfc a₀ ha₀ v₀ y).eventually_const_lt (by have := hmin y; linarith)
  obtain ⟨N, hNs, hNo, hN₀⟩ := _root_.mem_nhds_iff.1 hev
  -- the bump
  obtain ⟨e, he, heΛ⟩ := Metric.isOpen_iff.1 hR.isOpen a₀ ha₀
  let φb : ContDiffBump a₀ := ⟨e / 4, e / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (φb : V → ℝ) := φb.contDiff
  have hρs : tsupport (φb : V → ℝ) ⊆ Λ := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change e / 2 < e; linarith)).trans heΛ
  -- the map
  set g := p1ks6Coef dec hR hu hu' As hDu' hρ hρs hm with hg
  let L : ScOperator ((ScBanach.const V).prod (C₁).W) (blocks (p1nsCst E3 As) δs h0s hmonos) :=
    ((p1g29Mi hu As hDu δs h0s hmonos).comp (p1g31In C₁)).comp
      (ScBanach.prodSndOp (ScBanach.const V) (C₁).W)
  let X : ((ScBanach.const V).prod (C₁).W) 0 → (p1nsX 8 As δs h0s hmonos) 0 := fun q =>
    (enc q.1, L 0 q, 0, 0)
  set G : Set (((ScBanach.const V).prod (C₁).W) 0) := N ∩ {q | q.1 ∈ Metric.ball a₀ (e / 4)} with hG
  have hGo : IsOpen G := hNo.inter (Metric.isOpen_ball.preimage continuous_fst)
  have hGd := p1nsi_isScDomain hGo
  have hXs : IsScSmooth (F := p1nsX 8 As δs h0s hmonos) G X := by
    have h1 : IsScSmooth (F := ScBanach.const (Fin 8 → ℝ)) G fun q => enc q.1 :=
      p1cc_sm_comp (f := fun v : V => enc v) enc.contDiff hGo
        ((ScBanach.prodFstOp (ScBanach.const V) (C₁).W).isScSmooth hGd)
    have hz : IsScSmooth (F := blocks (p1nsCst E3 As) δs h0s hmonos) G fun _ => 0 :=
      isScSmooth_const_of_mem_smooth hGd (zero_mem _)
    exact h1.scPair hGd ((L.isScSmooth hGd).scPair hGd (hz.scPair hGd hz))
  refine ⟨G, fun q => p1g14F hu' hDu' GB δs h0s hmonos g (X q), hGo,
    ⟨hN₀, Metric.mem_ball_self (by positivity)⟩,
    (isScSmooth_p1g14F hu' hDu' GB δs h0s hmonos g).comp hGd (isScDomain_univ _) hXs
      (mapsTo_univ _ _), fun q hq => ?_⟩
  have haΛ : q.1 ∈ Λ := heΛ (Metric.ball_subset_ball (by linarith) hq.2)
  have hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((u' y : S2) : E3)
      ((p1ks6Tg R u q.1 (p1g20Sec C₁ q.2) y : S2) : E3) := fun y => (hNs hq.1 y (mem_univ y)).le
  have hhemi : ∀ y, p1ks6Tg R u q.1 (p1g20Sec C₁ q.2) y ∈ ncM_hemi (u' y) := fun y =>
    lt_of_lt_of_le (by linarith) (hmar y)
  have hsp := p1g20Sec_spec C₁ q.2
  have hrep := p1ks6_SB_isRep (h0s := h0s) (hmonos := hmonos) hR GB hu hu' hDu' hρ hρs hm
    (a := q.1) (ξ := p1g20Sec C₁ q.2) (X := X q)
    (hed q.1)
    (p1g29Mi_isRep hu As hDu δs h0s hmonos hsp.2)
    (φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.2)) hmar
  have hTc : Continuous (p1ks6Tg R u q.1 (p1g20Sec C₁ q.2)) :=
    continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := fun p : (V × (C₁).W 0) × S2 =>
      p1ks6Tg R u p.1.1 (p1g20Sec C₁ p.1.2) p.2) (f := fun y : S2 => (q, y))
      (p1ks6_continuousAt hu hDu δs h0s hmonos hR haΛ q.2 y) (by fun_prop)
  have hcont : IsContSection (X := sphere3) u' (p1g6Eta u' (p1ks6Tg R u q.1 (p1g20Sec C₁ q.2))) :=
    p1g6_isContSection hu'.continuous hTc hhemi
  have hval : (p1g14F hu' hDu' GB δs h0s hmonos g (X q)).1 =
      p1nsSB GB δs h0s hmonos g 0 (X q) := by
    rw [p1g14F_val]
    exact p1g10Pr_fix (C₂) (Submodule.le_topologicalClosure _
      ⟨_, hcont, fun _ _ hxy => absurd hxy (notMem_empty _), hrep⟩)
  have hsec : p1g20Sec C₂ (p1g14F hu' hDu' GB δs h0s hmonos g (X q)) =
      p1g6Eta u' (p1ks6Tg R u q.1 (p1g20Sec C₁ q.2)) :=
    p1g20Sec_eq hcont (by rw [hval]; exact hrep)
  refine ⟨haΛ, fun y => ?_⟩
  rw [hsec]
  exact p1g6_ex_eta hhemi y

end Map

/-! ## 4. The composition with a smooth map -/

section Post

variable {u u' : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') {As : SectionAtlas (E := E2) sphere3 ncMU}
  (hDu : DiscsInChartsAt u As) (hDu' : DiscsInChartsAt u' As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

set_option quotPrecheck false in
local notation "C₁" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "C₂" => p1g14C hu' As hDu' δs h0s hmonos

/-- A smooth map of `S²` as a family over a point. -/
lemma p1ks_fam {ψ : S2 → S2} (hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ) :
    P1ksFam (V := PUnit.{1}) (fun _ _ => ψ) univ where
  isOpen := isOpen_univ
  smooth a _ y w := (hψ w).comp ((a, y), w) contMDiffAt_snd

/-- **The composition with a smooth map `ψ` near `v₀`**: the sc-smooth map `F` with
`ex(u', F v) = ψ ∘ ex(u, v)`, for `v₀` with `ψ(ex(u, v₀)(y))` in the open hemisphere of `u'(y)`. -/
theorem p1ks_post {ψ : S2 → S2} (hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ) {v₀ : (C₁).W 0}
    (hh : ∀ y, ψ (p1hsU C₁ v₀ y) ∈ ncM_hemi (u' y)) :
    ∃ (G : Set ((C₁).W 0)) (F : (C₁).W 0 → (C₂).W 0), IsOpen G ∧ v₀ ∈ G ∧ IsScSmooth G F ∧
      ∀ v ∈ G, ∀ y, p1hsU C₂ (F v) y = ψ (p1hsU C₁ v y) := by
  obtain ⟨G, F, hG, hm, hF, H⟩ := p1ks6_change hu hu' hDu hDu' δs h0s hmonos
    (enc := (0 : PUnit.{1} →L[ℝ] (Fin 8 → ℝ))) (dec := 0) (fun _ => rfl) (p1ks_fam hψ)
    (mem_univ PUnit.unit) (v₀ := v₀) hh
  let P : (C₁).W 0 → ((ScBanach.const PUnit.{1}).prod (C₁).W) 0 := fun v => (PUnit.unit, v)
  have hPc : Continuous P := continuous_const.prodMk continuous_id
  have hGo : IsOpen (P ⁻¹' G) := hG.preimage hPc
  have hGd := p1nsi_isScDomain hGo
  have hP : IsScSmooth (F := (ScBanach.const PUnit.{1}).prod (C₁).W) (P ⁻¹' G) P :=
    IsScSmooth.scPair hGd (isScSmooth_const_of_mem_smooth hGd (zero_mem _))
      ((ScOperator.id (C₁).W).isScSmooth hGd)
  exact ⟨P ⁻¹' G, fun v => F (P v), hGo, hm,
    IsScSmooth.comp hGd (p1nsi_isScDomain hG) hF hP fun v hv => hv, fun v hv y => (H _ hv).2 y⟩

end Post

/-! ## 5. The comparison of the charts at smooth centres -/

section Trans

variable {d : ℝ} {O₁ O₂ O₃ : Type 1} [TopologicalSpace O₁] [T2Space O₁] [ParacompactSpace O₁]
  [TopologicalSpace O₂] [T2Space O₂] [ParacompactSpace O₂] [TopologicalSpace O₃] [T2Space O₃]
  [ParacompactSpace O₃] {P₁ : MPolyfold O₁} {o₁ : O₁ → StableMap omS2 3 3 d} {P₂ : MPolyfold O₂}
  {o₂ : O₂ → StableMap omS2 3 3 d} {P₃ : MPolyfold O₃} {o₃ : O₃ → StableMap omS2 3 3 d}
  {q : O₁} {q' : O₂} {q'' : O₃}

/-- **Local comparisons compose**: `τ₂ ∘ τ₁`, with the maps related by `φ ∘ ψ`. -/
theorem P1ksLocAt.comp {ψ φ : S2 → S2} (h : P1ksLocAt ψ P₁ o₁ P₂ o₂ q q')
    (h' : P1ksLocAt φ P₂ o₂ P₃ o₃ q' q'') : P1ksLocAt (fun y => φ (ψ y)) P₁ o₁ P₃ o₃ q q'' := by
  obtain ⟨V, τ, g, hV, hq, rfl, hi, hd⟩ := h
  obtain ⟨V', τ', g', hV', hq', rfl, hi', hd'⟩ := h'
  have ho : IsOpen (V ∩ τ ⁻¹' V') := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hV hV'
  have h1 := hd.restrict ho inter_subset_left
  have hsub : τ '' (V ∩ τ ⁻¹' V') ⊆ V' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  rw [← h1.image_eq] at h1
  have h2 := hd'.restrict h1.isOpen_target hsub
  have h3 := h2.comp h1
  refine ⟨V ∩ τ ⁻¹' V', τ' ∘ τ, g ∘ g', ho, ⟨hq, hq'⟩, rfl, fun x hx => ?_, ?_⟩
  · exact (hi x hx.1).comp (hi' _ hx.2)
  · rw [h3.image_eq]
    exact h3

/-- The comparison of two charts is the comparison through the identity. -/
theorem p1ks_locAt_id : P1ksLocAt id P₁ o₁ P₂ o₂ q q' ↔ P1zfLocAt P₁ o₁ P₂ o₂ q q' :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      forall₂_congr fun _ _ => p1ks_rel_id

/-- Change of the charts on both sides. -/
theorem P1ksLocAt.change {ψ : S2 → S2} {O₄ : Type 1} [TopologicalSpace O₄] [T2Space O₄]
    [ParacompactSpace O₄] {P₄ : MPolyfold O₄} {o₄ : O₄ → StableMap omS2 3 3 d} {q₃ : O₄}
    (h : P1zfLocAt P₁ o₁ P₂ o₂ q q') (h' : P1ksLocAt ψ P₂ o₂ P₃ o₃ q' q'')
    (h'' : P1zfLocAt P₃ o₃ P₄ o₄ q'' q₃) : P1ksLocAt ψ P₁ o₁ P₄ o₄ q q₃ :=
  ((p1ks_locAt_id.2 h).comp h').comp (p1ks_locAt_id.2 h'')

end Trans

section Sm

variable {d : ℝ}

/-- The relation `β ≅ ψ ∘ α` for two maps on `sphere3`. -/
theorem p1ks_sm_iff {ψ : S2 → S2} {K K' : P1hsCen} {x : K.C.W 0} {x' : K'.C.W 0} :
    P1ksRel ψ (p1hsStable K d x) (p1hsStable K' d x') ↔
      ∀ y, p1hsU K'.C x' y = ψ (p1hsU K.C x y) := by
  constructor
  · rintro ⟨f, h⟩ y
    have h := h y
    rw [show f.φ y = y from p1sm_sphere3_iso_apply f y] at h
    exact h
  · exact fun h => ⟨NodalSurface.Iso.refl sphere3, h⟩

/-- The discs of an atlas with `P1g26Atlas` are mapped into the hemispheres of the centres. -/
lemma p1ks_hem {u : sphere3.S → S2} {As : SectionAtlas (E := E2) sphere3 ncMU}
    (h : P1g26Atlas u As) (i) (p : ℝ × ℝ) (hp : p ∈ KP) :
    u (sphere3.discPt (As.center i) (As.ε i) p) ∈ ncM_hemi (u (As.center i)) := by
  have hp1 : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 := by
    simp only [KP, mem_ofPred_eq] at hp; linarith
  have hw : sphere3.place (As.center i) (As.ε i) p ∈
      Metric.ball (extChartAt 𝓘(ℝ, E2) (As.center i) (As.center i)) (As.ε i) := by
    have hε := As.ε_pos i
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le]
    have hn : ‖EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    nlinarith
  have h1 := h.2 i _ hw
  change 0 < inner ℝ ((u (As.center i) : S2) : E3) _
  rw [real_inner_comm]
  exact h1

/-- A point of a chart with the same centre and another atlas, with the same map. -/
lemma p1ks_same_centre {K K₁ : P1hsCen} (h : K₁.C.u = K.C.u) (x : K.C.W 0) :
    ∃ x₁ : K₁.C.W 0, p1hsU K₁.C x₁ = p1hsU K.C x := by
  obtain ⟨x₁, hx₁⟩ := p1hs_rep_of_hemi (α := p1hsStable K 1 x) (NodalSurface.Iso.refl sphere3) K₁.C
    fun y => by rw [h]; exact p1hsU_hemi K.C x y
  have hR : x₁ ∈ Metric.ball (0 : K₁.C.W 0) (‖x₁‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
  exact ⟨x₁, (p1hsStable_iso_iff.1 (p1hs_iso_of_rep (hx₁ _ hR))).symm⟩

/-- **Two charts at smooth centres are locally comparable through `ψ`** at every pair of points
with `Ψ_{u'}(q') ≅ ψ ∘ Ψ_u(q)`, for all centres, weights and radii. -/
theorem p1ks_loc_sm (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hψ : P1ksHas ψ d) (K K' : P1hsCen)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (q : p1ggcO K.C.W R) (q' : p1ggcO K'.C.W R')
    (hi : P1ksRel ψ (p1hsMap K R d q) (p1hsMap K' R' d q')) :
    P1ksLocAt ψ (p1ggcPoly K.C.W hR) (p1hsMap K R d) (p1ggcPoly K'.C.W hR') (p1hsMap K' R' d)
      q q' := by
  obtain ⟨As, -, hD, hD', hat, hat'⟩ := p1hk7_exists_atlas K.C.hu.continuous K'.C.hu.continuous
  let δs := K.C.δ
  let K₁ : P1hsCen := ⟨p1g14C K.C.hu As hD K.C.δ K.C.h0 K.C.hmono, K.cls, p1ks_hem hat⟩
  let K₂ : P1hsCen := ⟨p1g14C K'.C.hu As hD' K.C.δ K.C.h0 K.C.hmono, K'.cls, p1ks_hem hat'⟩
  obtain ⟨x₁, hx₁⟩ := p1ks_same_centre (K := K) (K₁ := K₁) rfl q.down.1
  obtain ⟨x₂, hx₂⟩ := p1ks_same_centre (K := K') (K₁ := K₂) rfl q'.down.1
  have hR₁ : 0 < ‖x₁‖ + 1 := by positivity
  have hR₂ : 0 < ‖x₂‖ + 1 := by positivity
  let q₁ : p1ggcO K₁.C.W (‖x₁‖ + 1) := ⟨⟨x₁, mem_ball_zero_iff.2 (lt_add_one _)⟩⟩
  let q₂ : p1ggcO K₂.C.W (‖x₂‖ + 1) := ⟨⟨x₂, mem_ball_zero_iff.2 (lt_add_one _)⟩⟩
  have h₀ : ∀ y, p1hsU K₂.C x₂ y = ψ (p1hsU K₁.C x₁ y) := fun y => by
    rw [hx₂, hx₁]; exact p1ks_sm_iff.1 hi y
  have h₀' : ∀ y, p1hsU K₁.C x₁ y = ψ.symm (p1hsU K₂.C x₂ y) := fun y => by
    rw [h₀ y]; exact (ψ.symm_apply_apply _).symm
  obtain ⟨G, F, hG, hm, hF, H⟩ := p1ks_post K.C.hu K'.C.hu hD hD' K.C.δ K.C.h0 K.C.hmono
    ψ.contMDiff (v₀ := x₁) fun y => by rw [← h₀ y]; exact p1hsU_hemi K₂.C x₂ y
  obtain ⟨G', F', hG', hm', hF', H'⟩ := p1ks_post K'.C.hu K.C.hu hD' hD K.C.δ K.C.h0 K.C.hmono
    ψ.symm.contMDiff (v₀ := x₂) fun y => by rw [← h₀' y]; exact p1hsU_hemi K₁.C x₁ y
  have e : F x₁ = x₂ := p1hsU_injective K₂.C (funext fun y => (H _ hm y).trans (h₀ y).symm)
  have e' : F' x₂ = x₁ := p1hsU_injective K₁.C (funext fun y => (H' _ hm' y).trans (h₀' y).symm)
  have hc : ContinuousOn F G := (hF 0).continuousOn_base
  have hc' : ContinuousOn F' G' := (hF' 0).continuousOn_base
  have hV : IsOpen (G ∩ F ⁻¹' Metric.ball (0 : K₂.C.W 0) (‖x₂‖ + 1)) :=
    hc.isOpen_inter_preimage hG Metric.isOpen_ball
  have hV' : IsOpen (G' ∩ F' ⁻¹' Metric.ball (0 : K₁.C.W 0) (‖x₁‖ + 1)) :=
    hc'.isOpen_inter_preimage hG' Metric.isOpen_ball
  have L : P1ksLocAt ψ (p1ggcPoly K₁.C.W hR₁) (p1hsMap K₁ (‖x₁‖ + 1) d) (p1ggcPoly K₂.C.W hR₂)
      (p1hsMap K₂ (‖x₂‖ + 1) d) q₁ q₂ := by
    refine p1ks_locAt _ _ _ _ ψ hψ rfl rfl
      (fun x x' hx => ULift.ext _ _ (Subtype.ext (p1hsStable_of_iso hx.some)))
      (fun x x' hx => ULift.ext _ _ (Subtype.ext (p1hsStable_of_iso hx.some)))
      hV ⟨hm, ?_⟩ (IsScSmooth.of_subset (p1nsi_isScDomain hV) inter_subset_left hF) e
      (fun x hx _ => hx.2) (fun x x' hx hx' => p1ks_sm_iff.2 fun y => ?_)
      hV' ⟨hm', ?_⟩ (IsScSmooth.of_subset (p1nsi_isScDomain hV') inter_subset_left hF')
      (fun x hx _ => hx.2) (fun x x' hx hx' => p1ks_sm_iff.2 fun y => ?_)
    · change F x₁ ∈ Metric.ball (0 : K₂.C.W 0) (‖x₂‖ + 1)
      rw [e]; exact q₂.down.2
    · rw [hx']; exact H _ hx.1 y
    · change F' x₂ ∈ Metric.ball (0 : K₁.C.W 0) (‖x₁‖ + 1)
      rw [e']; exact q₁.down.2
    · rw [hx']; exact H' _ hx.1 y
  exact L.change (p1hs_loc K K₁ hR hR₁ d q q₁ (p1hsStable_iso_iff.2 hx₁.symm))
    (p1hs_loc K₂ K' hR₂ hR' d q₂ q' (p1hsStable_iso_iff.2 hx₂))

end Sm

end GWMemoir
