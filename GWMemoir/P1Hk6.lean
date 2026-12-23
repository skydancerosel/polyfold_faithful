import GWMemoir.P1Hk5
import GWMemoir.P1GlGl34

/-!
# The change of the smooth centre with a family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12, Theorem 5.7
(pp. 107, 164–169: the composition with smooth functions) and Lemmas 3.14–3.17 (pp. 72–75), for
`Q = S²` with the radial local addition.

Let `u`, `u' : S² → S²` be smooth and let `R(a, y)` be a family of Möbius maps, smooth in
`(a, y)`, `a` in an open set `Λ` of a vector space `V` of dimension at most `8`.  For sections
`ξ` of `u*TS²` the map

  `(a, ξ) ↦ ξ'`, `ex(u'(y), ξ'(y)) = R(a, y)(ex(u(y), ξ(y)))`

is defined where `R(a, y)(ex(u(y), ξ(y)))` is in the open hemisphere of `u'(y)` for all `y`, and it
is sc-smooth in `(a, ξ)`.  For `R = 1` it is the change of centre of `GWMemoir.P1GlGl11`.

* `p1hk6T`, `p1hk6I`, `p1hk6E`: the pointwise data; `contDiff_p1hk6G`, `p1hk6Coef`: the
  coefficients;
* `p1hk6_SB_isRep`: the output blocks represent `ξ'`;
* **`p1hk6_change`**: the sc-smooth map near `(a₀, ξ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The pointwise data -/

/-- **The family `R(a, y)` is smooth in `(a, y)`** over the open set `Λ`. -/
structure P1hkTw {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : V → S2 → p1Conf3)
    (Λ : Set V) : Prop where
  isOpen : IsOpen Λ
  smooth : ∀ a ∈ Λ, ∀ y : S2, ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) p1I3 ∞
    (fun q : V × S2 => R q.1 q.2) (a, y)

section Pt

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (dec : (Fin 8 → ℝ) →L[ℝ] V)
  (R : V → S2 → p1Conf3) {Λ : Set V} (z : S2) (ε : ℝ) (u u' : sphere3.S → S2)
  (ρ : V → ℝ) (m : ℝ)

/-- The parameter `a` of a point of the coefficients. -/
def p1hk6A (P : P1nsPS) : V := dec (p1nsLamOf P)

/-- `ι u(y) + V`. -/
def p1hk6E (P : P1nsPS) : E3 := ((u (p1g14Y z ε P) : S2) : E3) + p1nsAOf P

/-- `⟪ι u(y), ι u(y) + V⟫`. -/
def p1hk6J (P : P1nsPS) : ℝ := inner ℝ ((u (p1g14Y z ε P) : S2) : E3) (p1hk6E z ε u P)

/-- **The target point** `R(a, y)(N(ι u(y) + V))`. -/
def p1hk6T (P : P1nsPS) : S2 := p1Mob (R (p1hk6A dec P) (p1g14Y z ε P)) (retr (p1hk6E z ε u P))

/-- The inner product `⟪u'(y), T⟫`, read through the chart at `u'(z)`. -/
def p1hk6I (P : P1nsPS) : ℝ :=
  inner ℝ (s2Inc (u' z) (p1g14Xu z ε u' P)) ((p1hk6T dec R z ε u P : S2) : E3)

/-- The factor of the coefficient after `χ(p)`. -/
def p1hk6Gt (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  ρ (p1hk6A dec P) * (p1nsRK (p1hk6J z ε u P) * (p1nsSig m (p1hk6I dec R z ε u u' P) *
    crd k (p1g6T (u' z) (p1g14Xu z ε u' P, ((p1hk6T dec R z ε u P : S2) : E3)))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1hk6G (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  chiP (p1nsPtOf P) * p1hk6Gt dec R z ε u u' ρ m k P

variable {dec R z ε u u' ρ m}

lemma contDiff_p1hk6A : ContDiff ℝ ∞ (p1hk6A dec) :=
  dec.contDiff.comp p1nsLamOf.contDiff

lemma contDiff_p1hk6E (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContDiff ℝ ∞ (p1hk6E z ε u) :=
  (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 2)).comp
    (hu.comp (contMDiff_p1g14Y z ε)))).add p1nsAOf.contDiff

lemma contDiff_p1hk6J (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) :
    ContDiff ℝ ∞ (p1hk6J z ε u) :=
  (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 2)).comp
    (hu.comp (contMDiff_p1g14Y z ε)))).inner ℝ (contDiff_p1hk6E hu)

/-- `P ↦ M_{c(P)}(w(P))` is smooth, if `c` and `w` are. -/
lemma p1hk6_mob {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V → p1Conf3} {w : V → S2}
    {P : V} (hc : ContMDiffAt 𝓘(ℝ, V) p1I3 ∞ c P) (hw : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E2) ∞ w P) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E2) ∞ (fun P => p1Mob (c P) (w P)) P := by
  have hp : ContMDiffAt 𝓘(ℝ, V) (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun P => (c P, w P)) P := hc.prodMk hw
  have h := ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) P (contMDiff_p1Mob _) hp
  exact h

/-- **The target point is `C^∞`** for `a ∈ Λ` where `ι u(y) + V ≠ 0`. -/
theorem contMDiffAt_p1hk6T (hR : P1hkTw R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {P : P1nsPS}
    (ha : p1hk6A dec P ∈ Λ) (hE : p1hk6E z ε u P ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (p1hk6T dec R z ε u) P := by
  have h1 : ContMDiffAt 𝓘(ℝ, P1nsPS) (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) ∞
      (fun P => (p1hk6A dec P, p1g14Y z ε P)) P :=
    contDiff_p1hk6A.contMDiff.contMDiffAt.prodMk (contMDiff_p1g14Y z ε P)
  have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, V).prod 𝓘(ℝ, E2)) (g := fun q : V × S2 => R q.1 q.2) P
    (hR.smooth _ ha _) h1
  have h3 : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (fun P => retr (p1hk6E z ε u P)) P :=
    (ncM_contMDiffAt_retr hE).comp P (contDiff_p1hk6E hu).contMDiff.contMDiffAt
  exact p1hk6_mob h2 h3

/-- **The factor after `χ(p)` is `C^∞`** where `u'(y)` lies in the chart at `u'(z)`. -/
theorem contDiffOn_p1hk6Gt (hR : P1hkTw R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1hk6Gt dec R z ε u u' ρ m k) (p1g14O z ε u') := by
  intro P hPO
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h1 : p1hk6A dec P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero contDiff_p1hk6A.continuous.continuousAt h1 _
  have hJ := (contDiff_p1hk6J (z := z) (ε := ε) hu).contDiffAt (x := P)
  by_cases h2 : p1hk6J z ε u P ∈ tsupport p1nsRK
  swap
  · have e := p1ns_eventually_zero hJ.continuousAt h2
      (fun P => p1nsSig m (p1hk6I dec R z ε u u' P) *
      crd k (p1g6T (u' z) (p1g14Xu z ε u' P, ((p1hk6T dec R z ε u P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1hk6Gt]
    rw [show p1nsRK (p1hk6J z ε u P') * _ = 0 from hP', mul_zero]
  have hE0 : p1hk6E z ε u P ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [show p1hk6J z ε u P = 0 by rw [p1hk6J, h0, inner_zero_right]] at this
    norm_num at this
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1hk6T dec R z ε u P : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P
      (contMDiffAt_p1hk6T hR hu (hρs h1) hE0)).contDiffAt
  have hX := contDiffAt_p1g14Xu hu' hPO
  have hIn : ContDiffAt ℝ ∞ (p1hk6I dec R z ε u u') P :=
    ((contDiff_s2Inc (u' z)).contDiffAt.comp P hX).inner ℝ hTc
  by_cases h3 : p1hk6I dec R z ε u u' P ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ns_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T (u' z) (p1g14Xu z ε u' P, ((p1hk6T dec R z ε u P : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1hk6Gt, show p1nsSig m (p1hk6I dec R z ε u u' P') * _ = 0 from hP', mul_zero, mul_zero]
  have hI0 : p1hk6I dec R z ε u u' P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T (u' z)) (p1g14Xu z ε u' P, ((p1hk6T dec R z ε u P : S2) : E3)) :=
    contDiffAt_p1g6T (u' z) hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T (u' z) (p1g14Xu z ε u' P, ((p1hk6T dec R z ε u P : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1g14Xu z ε u' P, ((p1hk6T dec R z ε u P : S2) : E3))) P
      (hX.prodMk hTc)
  exact (hρ.comp contDiff_p1hk6A).contDiffAt.mul ((contDiff_p1nsRK.contDiffAt.comp P hJ).mul
    (((contDiff_p1nsSig m).contDiffAt.comp P hIn).mul ((crdL k).contDiff.contDiffAt.comp P hO)))

/-- **The coefficient is `C^∞`** when the discs of `z` lie in the chart of `S²` at `u'(z)`. -/
theorem contDiff_p1hk6G (hR : P1hkTw R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m)
    (hD : ∀ p ∈ KP, u' (sphere3.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u' z)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1hk6G dec R z ε u u' ρ m k) :=
  s2_contDiff_mul_of_closed (K := p1nsPtOf ⁻¹' KP) (contDiff_chiP.comp p1nsPtOf.contDiff)
    (fun _ hP => chiP_eq_zero hP) (isClosed_KP.preimage p1nsPtOf.continuous)
    (isOpen_p1g14O hu'.continuous) (fun _ hP => hD _ hP) (contDiffOn_p1hk6Gt hR hu hu' hρ hρs hm k)

lemma p1hk6G_zero (k : Fin (Module.finrank ℝ E2)) : p1hk6G dec R z ε u u' ρ m k 0 = 0 := by
  rw [p1hk6G, map_zero, chiP_zero, zero_mul]

/-- **The coefficients** on an atlas of `sphere3` whose discs lie in the charts for `u'`. -/
def p1hk6Coef (dec : (Fin 8 → ℝ) →L[ℝ] V) (hR : P1hkTw R Λ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hD : DiscsInChartsAt u' As) (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m) : P1nsCoef As 8 where
  g i k := p1hk6G dec R (As.center i) (As.ε i) u u' ρ m k
  cd i k := contDiff_p1hk6G hR hu hu' hρ hρs hm (hD i) k
  g0 _ k := p1hk6G_zero k

end Pt

/-! ## 2. The output blocks -/

section Rep

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {dec : (Fin 8 → ℝ) →L[ℝ] V}
  {R : V → S2 → p1Conf3} {Λ : Set V} {u u' : sphere3.S → S2}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- The target map `y ↦ R(a, y)(ex(u(y), ξ(y)))`. -/
def p1hk6Tg (R : V → S2 → p1Conf3) (u : sphere3.S → S2) (a : V) (ξ : Section E2 sphere3)
    (y : S2) : S2 := p1Mob (R a y) (ncM_localAddition.ex ⟨u y, ξ y⟩)

/-- **The output blocks represent `ξ' = ex_{u'}⁻¹ ∘ T`** in the atlas `As` read at `u'`. -/
theorem p1hk6_SB_isRep (hR : P1hkTw R Λ) (GB : GlueData (p1nsCst E3 As))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
    (hDu' : DiscsInChartsAt u' As) {ρ : V → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    {m : ℝ} (hm : 0 < m) {a : V} {ξ : Section E2 sphere3} {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hXl : dec (X.1 : Fin 8 → ℝ) = a)
    (hX1 : IsRep (A := p1nsCst E3 As) (fun y => incD (u y) (ξ y)) X.2.1) (hρ1 : ρ a = 1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((u' y : S2) : E3) ((p1hk6Tg R u a ξ y : S2) : E3)) :
    IsRep (A := reAtlasD u' As hDu') (p1g6Eta u' (p1hk6Tg R u a ξ))
      (p1nsSB GB δs h0s hmonos (p1hk6Coef dec hR hu hu' As hDu' hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [
    coeFn_p1nsSB GB δs h0s hmonos (p1hk6Coef dec hR hu hu' As hDu' hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l] with p hp h1p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set T := p1hk6Tg R u a ξ with hTdef
  change discCut p * p1hk6G dec R z ε u u' ρ m k _ =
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
  have hA : p1hk6A dec P = a := by
    unfold p1hk6A; rw [hlam, hXl]
  have hE : p1hk6E z ε u P = ((u y : S2) : E3) + incD (u y) (ξ y) := by
    unfold p1hk6E; rw [hY, hAv]
  have hJ : p1hk6J z ε u P = 1 := by
    unfold p1hk6J; rw [hE, hY]; exact ncM_inner_lift _ _
  have hT : p1hk6T dec R z ε u P = T y := by
    unfold p1hk6T; rw [hE, hA, hY]; rfl
  have hX : p1g14Xu z ε u' P = extChartAt 𝓘(ℝ, E2) (u' z) (u' y) := by
    unfold p1g14Xu; rw [hY]
  have hIn : p1hk6I dec R z ε u u' P = inner ℝ ((u' y : S2) : E3) ((T y : S2) : E3) := by
    unfold p1hk6I; rw [hX, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : T y ∈ ncM_hemi (u' y) := by
    change 0 < inner ℝ ((u' y : S2) : E3) ((T y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hInd : 2 * m ≤ p1hk6I dec R z ε u u' P := by rw [hIn]; exact hmar y
  unfold p1hk6G p1hk6Gt
  rw [hpt, hchi, hA, hρ1, hJ, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hX, hT,
    p1g6T_eq hsrc hhemi]
  ring

end Rep

/-! ## 3. The sc-smooth map -/

section Map

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : V → S2 → p1Conf3} {Λ : Set V} {u u' : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
  (hDu' : DiscsInChartsAt u' As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

set_option quotPrecheck false in
local notation "C₁" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "C₂" => p1g14C hu' As hDu' δs h0s hmonos

/-- The target map is continuous in `(a, v, y)`. -/
lemma p1hk6_continuousAt (hR : P1hkTw R Λ) {a : V} (ha : a ∈ Λ) (v : (C₁).W 0) (y : S2) :
    ContinuousAt (fun q : (V × (C₁).W 0) × S2 =>
      p1hk6Tg R u q.1.1 (p1g20Sec C₁ q.1.2) q.2) ((a, v), y) := by
  have h1 : ContinuousAt (fun q : (V × (C₁).W 0) × S2 => R q.1.1 q.2) ((a, v), y) :=
    ContinuousAt.comp (g := fun q : V × S2 => R q.1 q.2)
      (f := fun q : (V × (C₁).W 0) × S2 => (q.1.1, q.2)) (hR.smooth a ha y).continuousAt
      (by fun_prop)
  have h2 : Continuous fun q : (V × (C₁).W 0) × S2 =>
      (ncM_localAddition.ex ⟨u q.2, p1g20Sec C₁ q.1.2 q.2⟩ : S2) :=
    (p1g30_continuous_ex₂ (C := C₁)).comp
      (f := fun q : (V × (C₁).W 0) × S2 => (q.1.2, q.2)) (by fun_prop)
  exact ContinuousAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun q : (V × (C₁).W 0) × S2 => (R q.1.1 q.2,
      (ncM_localAddition.ex ⟨u q.2, p1g20Sec C₁ q.1.2 q.2⟩ : S2)))
    contMDiff_p1Mob.continuous.continuousAt (h1.prodMk h2.continuousAt)

/-- **The change of centre with a family of Möbius maps** near `(a₀, v₀)`. -/
theorem p1hk6_change {enc : V →L[ℝ] (Fin 8 → ℝ)} {dec : (Fin 8 → ℝ) →L[ℝ] V}
    (hed : ∀ v, dec (enc v) = v) (hR : P1hkTw R Λ) {a₀ : V} (ha₀ : a₀ ∈ Λ) {v₀ : (C₁).W 0}
    (hh : ∀ y, p1hk6Tg R u a₀ (p1g20Sec C₁ v₀) y ∈ ncM_hemi (u' y)) :
    ∃ (G : Set (((ScBanach.const V).prod (C₁).W) 0))
      (F : ((ScBanach.const V).prod (C₁).W) 0 → (C₂).W 0),
      IsOpen G ∧ (a₀, v₀) ∈ G ∧ IsScSmooth G F ∧ ∀ q ∈ G, q.1 ∈ Λ ∧
        ∀ y, ncM_localAddition.ex ⟨u' y, p1g20Sec C₂ (F q) y⟩ =
          p1hk6Tg R u q.1 (p1g20Sec C₁ q.2) y := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the margin at the base point
  set f : (V × (C₁).W 0) × S2 → ℝ := fun q =>
    inner ℝ ((u' q.2 : S2) : E3) ((p1hk6Tg R u q.1.1 (p1g20Sec C₁ q.1.2) q.2 : S2) : E3) with hf
  have hfc : ∀ a ∈ Λ, ∀ v y, ContinuousAt f ((a, v), y) := fun a ha v y =>
    ((continuous_subtype_val.comp (hu'.continuous.comp continuous_snd)).continuousAt).inner
      (ContinuousAt.comp (g := ((↑) : S2 → E3)) continuous_subtype_val.continuousAt
        (p1hk6_continuousAt hu hDu δs h0s hmonos hR ha v y))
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
  set g := p1hk6Coef dec hR hu hu' As hDu' hρ hρs hm with hg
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
      ((p1hk6Tg R u q.1 (p1g20Sec C₁ q.2) y : S2) : E3) := fun y => (hNs hq.1 y (mem_univ y)).le
  have hhemi : ∀ y, p1hk6Tg R u q.1 (p1g20Sec C₁ q.2) y ∈ ncM_hemi (u' y) := fun y =>
    lt_of_lt_of_le (by linarith) (hmar y)
  have hsp := p1g20Sec_spec C₁ q.2
  have hrep := p1hk6_SB_isRep (h0s := h0s) (hmonos := hmonos) hR GB hu hu' hDu' hρ hρs hm
    (a := q.1) (ξ := p1g20Sec C₁ q.2) (X := X q)
    (hed q.1)
    (p1g29Mi_isRep hu As hDu δs h0s hmonos hsp.2)
    (φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.2)) hmar
  have hTc : Continuous (p1hk6Tg R u q.1 (p1g20Sec C₁ q.2)) :=
    continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := fun p : (V × (C₁).W 0) × S2 =>
      p1hk6Tg R u p.1.1 (p1g20Sec C₁ p.1.2) p.2) (f := fun y : S2 => (q, y))
      (p1hk6_continuousAt hu hDu δs h0s hmonos hR haΛ q.2 y) (by fun_prop)
  have hcont : IsContSection (X := sphere3) u' (p1g6Eta u' (p1hk6Tg R u q.1 (p1g20Sec C₁ q.2))) :=
    p1g6_isContSection hu'.continuous hTc hhemi
  have hval : (p1g14F hu' hDu' GB δs h0s hmonos g (X q)).1 =
      p1nsSB GB δs h0s hmonos g 0 (X q) := by
    rw [p1g14F_val]
    exact p1g10Pr_fix (C₂) (Submodule.le_topologicalClosure _
      ⟨_, hcont, fun _ _ hxy => absurd hxy (notMem_empty _), hrep⟩)
  have hsec : p1g20Sec C₂ (p1g14F hu' hDu' GB δs h0s hmonos g (X q)) =
      p1g6Eta u' (p1hk6Tg R u q.1 (p1g20Sec C₁ q.2)) :=
    p1g20Sec_eq hcont (by rw [hval]; exact hrep)
  refine ⟨haΛ, fun y => ?_⟩
  rw [hsec]
  exact p1g6_ex_eta hhemi y

end Map

end GWMemoir
