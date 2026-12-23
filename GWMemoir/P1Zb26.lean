import GWMemoir.P1Zb25

/-!
# Two families have the same Fredholm problem near the solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6–1.12
(pp. 7–9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1zb_points_Z`, **`p1zb_points_W`**: a point of `|W_X|` and a point of `|W_Y|` are the same point
  of `|W_{X,Y}|` iff there is an isomorphism of the stable maps which carries the `(0,1)`-forms to
  each other by pull-back; so the common part is identified by `[α, ξ] ↦ [α, ξ]`;
* `P1zbJoin d d' r r'`: a strong polyfold bundle with an sc-Fredholm section, evaluation maps and an
  orientation, which contains the bundles of `d` and of `d'`, with their sections, evaluation maps
  and orientations `r`, `r'`, as open parts, such that the common part contains all solutions;
* **`p1zb_join`**: it exists for two families below the size of a system, with the natural orientations;
* **`p1zb_models`**: below one size any two models of `W → Z` with transitions given by the
  pull-back of forms have this property;
* **`p1zb_orient`**: the orientation `M.orient h` agrees with the natural one over an open and closed
  part which contains the smooth chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The points of the common part -/

section Union

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) {HX : P1zbIn X} {HY : P1zbIn Y}
  (τX : P1zbTr X HX) (τY : P1zbTr Y HY)

local notation "aX" => P1zbSys.adm S hX
local notation "aY" => P1zbSys.adm S hY
local notation "UD" => p1zbUD (aX) (aY) HX HY
local notation "UΨ" => p1zbUΨ (aX) (aY)
local notation "UT" => p1zbUT S hX hY HX HY
local notation "HC" => p1zbU_hcov (aX) (aY)
local notation "UU" => p1zbUU_good (aX) (aY) HX HY

include S hX hY in
/-- **A point of `|Z_X|` and a point of `|Z_Y|` are the same point of `|Z_{X,Y}|`** iff the stable
maps are isomorphic. -/
theorem p1zb_points_Z (α : (p1g2Cat X.F).Obj) (β : (p1g2Cat Y.F).Obj) :
    p1zfUL X.toP1zfPack Y.toP1zfPack ((p1g2Cat X.F).π α) =
      p1zfUR X.toP1zfPack Y.toP1zfPack ((p1g2Cat Y.F).π β) ↔
        Nonempty (StableMap.Iso α.1 β.1) := by
  rw [← (p1zfUIncl_injective (aX) (aY)).eq_iff]
  exact p1zfCl_eq (ρ := ρ) (α := ⟨α.1, p1zf_ob_cls (aX) α⟩) (β := ⟨β.1, p1zf_ob_cls (aY) β⟩)

/-- **A point of `|W_X|` and a point of `|W_Y|` are the same point of `|W_{X,Y}|`** iff there is an
isomorphism of the stable maps such that the pull-back carries the form of the first to the form of
the second. -/
theorem p1zb_points_W (i j) (k : (p1gbAllB (p1zbNd X HX) i).K) (k' : (p1gbAllB (p1zbNd Y HY) j).K) :
    p1zbJL S hX hY HY τX (mbE _ τX.T i k) = p1zbJR S hX hY HX τY (mbE _ τY.T j k') ↔
      ∃ f : StableMap.Iso ((p1zbW X HX i).ob ((p1zbW X HX i).p k))
          ((p1zbW Y HY j).ob ((p1zbW Y HY j).p k')),
        ∀ ξ, (p1zbW X HX i).Rep k ξ → (p1zbW Y HY j).Rep k' (f.symm.φ.pullbackForm ξ) := by
  rw [p1zbJL_E, p1zbJR_E]
  refine (mb_π_eq_iff (HC) (UT) _ _).trans ?_
  have gi := (UU) (.inl i)
  have gj := (UU) (.inr j)
  constructor
  · rintro ⟨h, e⟩
    have h' := (p1zbU_rel_iff (aX) (aY) _ _ _ _).1 h
    have geo := p1zbT_geo (p1zbU_rel_iff (aX) (aY)) (UU) (p1zbUU_loc S hX hY HX HY) h'
    obtain ⟨f⟩ := h'
    exact ⟨f, fun ξ hξ => geo k rfl k' rfl e.symm f ξ hξ⟩
  · rintro ⟨f, hf⟩
    have h' : Nonempty (StableMap.Iso
        (p1zbUOb X.toP1zfPack Y.toP1zfPack (.inl i) ((UD (.inl i)).p k))
        (p1zbUOb X.toP1zfPack Y.toP1zfPack (.inr j) ((UD (.inr j)).p k'))) := ⟨f⟩
    have geo := p1zbT_geo (p1zbU_rel_iff (aX) (aY)) (UU) (p1zbUU_loc S hX hY HX HY) h'
    refine ⟨(p1zbU_rel_iff (aX) (aY) _ _ _ _).2 h', ?_⟩
    obtain ⟨ξ, hξ⟩ := gi.ex k
    let v := (UT).T (.inl i) (.inr j) ((UD (.inl i)).p k) ((UD (.inr j)).p k')
      ((UD (.inl i)).fiber _ ⟨k, rfl⟩)
    have h1 : (UD (.inr j)).p ((UD (.inr j)).lift ((UD (.inr j)).p k') v) = (UD (.inr j)).p k' :=
      (UD (.inr j)).p_lift _ v
    obtain ⟨f₁⟩ : Nonempty (StableMap.Iso
        (p1zbUOb X.toP1zfPack Y.toP1zfPack (.inl i) ((UD (.inl i)).p k))
        (p1zbUOb X.toP1zfPack Y.toP1zfPack (.inr j)
          ((UD (.inr j)).p ((UD (.inr j)).lift ((UD (.inr j)).p k') v)))) := by rw [h1]; exact h'
    have r₁ := geo k rfl _ h1 (p1zb_fiber_lift (UD (.inr j) |>.p k') v) f₁ ξ hξ
    have r₂ := (congrArg (fun z => (p1zbW Y HY j).Rep k' z) (p1zb_pull_via f₁ f ξ)).mp (hf ξ hξ)
    have e : (UD (.inr j)).lift ((UD (.inr j)).p k') v = k' :=
      gj.uniq _ _ h1 (f₁.symm.trans f) _ r₁ r₂
    have h2 : ((UD (.inr j)).fiber ((UD (.inr j)).p k')).symm v = ⟨k', rfl⟩ := Subtype.ext e
    change v = _
    rw [← h2, ContinuousLinearEquiv.apply_symm_apply]

end Union

/-! ## 2. A common Fredholm problem -/

/-- The point of `Z` of a stable map. -/
def P1zbDat.cl (e : P1zbDat) (α : (p1g2Cat e.D).Obj) : e.ZPt := (p1g2Cat e.D).π α

/-- **A Fredholm problem which contains those of `d` and `d'` as open parts.**  A strong bundle
`p : W → Z` over a polyfold with an sc-Fredholm section `s`, evaluation maps `Z → (S²)³` and an
orientation `o` of `s`; open embeddings of `|Z_d|`, `|W_d|` and of `|Z_{d'}|`, `|W_{d'}|`, which are
given by local strong bundle isomorphisms of the representatives and carry the sections, the
evaluation maps and the orientations `r`, `r'` to `s`, the evaluation maps and `o`; two points are
the same in `Z` iff the stable maps are isomorphic; and the common part contains all solutions. -/
structure P1zbJoin (d d' : P1zbDat) (r : OrientationRep d.dbar) (r' : OrientationRep d'.dbar) where
  Z : Type 1
  W : Type 1
  [topZ : TopologicalSpace Z]
  [topW : TopologicalSpace W]
  p : W → Z
  /-- The strong polyfold bundle. -/
  c : StrongPolyfoldBundle p
  /-- The section. -/
  s : FredholmSection c
  /-- The evaluation maps. -/
  ev : ScMap c.polyfold (powClass E2 S2 3)
  /-- The orientation. -/
  o : OrientationRep s
  L : d.ZPt → Z
  LW : d.WPt → W
  R : d'.ZPt → Z
  RW : d'.WPt → W
  L_open : @IsOpenEmbedding _ _ d.topZ topZ L
  R_open : @IsOpenEmbedding _ _ d'.topZ topZ R
  LW_open : @IsOpenEmbedding _ _ d.topW topW LW
  RW_open : @IsOpenEmbedding _ _ d'.topW topW RW
  L_proj : ∀ w, p (LW w) = L (d.proj w)
  R_proj : ∀ w, p (RW w) = R (d'.proj w)
  L_sec : ∀ z, LW (d.sec z) = ScSection.toFun s.1 (L z)
  R_sec : ∀ z, RW (d'.sec z) = ScSection.toFun s.1 (R z)
  L_ev : ∀ z, ev.toFun (L z) = d.ev.toFun z
  R_ev : ∀ z, ev.toFun (R z) = d'.ev.toFun z
  /-- The strong bundle structure and the orientation of `d`. -/
  L_or : P1zbOrMatch r o L LW
  /-- The strong bundle structure and the orientation of `d'`. -/
  R_or : P1zbOrMatch r' o R RW
  /-- The two parts cover `Z`. -/
  cover : range L ∪ range R = univ
  weight : d.D.d = d'.D.d
  /-- Two points agree in `Z` iff the stable maps are isomorphic. -/
  points : ∀ α β, L (d.cl α) = R (d'.cl β) ↔ Nonempty (StableMap.Iso (weight ▸ α.1) β.1)
  /-- The common part contains all solutions. -/
  sol : ∀ α : StableMap omS2 3 3 d.D.d, P1soSol α →
    ∃ β β', Nonempty (α.Iso β.1) ∧ L (d.cl β) = R (d'.cl β')

section Union

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) {HX : P1zbIn X} {HY : P1zbIn Y}
  (τX : P1zbTr X HX) (τY : P1zbTr Y HY)

local notation "aX" => P1zbSys.adm S hX
local notation "aY" => P1zbSys.adm S hY

include S hX hY in
/-- **Two families below the size of a system have a common Fredholm problem**, for the natural
orientations. -/
theorem p1zb_join (sX : P1zfAll X.F) (sY : P1zfAll Y.F) {oX : τX.Or} {oY : τY.Or}
    (nX : τX.Nat oX) (nY : τY.Nat oY) (wX : τX.dat.Wit oX) (wY : τY.dat.Wit oY) :
    Nonempty (P1zbJoin τX.dat τY.dat (τX.dat.rep oX wX) (τY.dat.rep oY wY)) := by
  have hn := p1zbUOo_nat S hX hY τX τY nX nY
  refine ⟨{
    Z := (p1zfUcat X.toP1zfPack Y.toP1zfPack).OrbitSpace
    W := p1zbUWPt S hX hY HX HY
    topZ := p1zfUTop (aX) (aY)
    topW := p1zbUTopW S hX hY HX HY
    p := _
    c := p1zbUBundle S hX hY HX HY
    s := p1zbUDbar S hX hY HX HY
    ev := p1zbUEv S hX hY HX HY
    o := p1zbUOrRep S hX hY HX HY _ hn
    L := p1zfUL X.toP1zfPack Y.toP1zfPack
    LW := p1zbJL S hX hY HY τX
    R := p1zfUR X.toP1zfPack Y.toP1zfPack
    RW := p1zbJR S hX hY HX τY
    L_open := p1zfUL_isOpenEmbedding (aX) (aY) _
    R_open := p1zfUR_isOpenEmbedding (aX) (aY) _
    LW_open := p1zbJL_isOpenEmbedding S hX hY τX
    RW_open := p1zbJR_isOpenEmbedding S hX hY τY
    L_proj := p1zbJL_proj S hX hY τX
    R_proj := p1zbJR_proj S hX hY τY
    L_sec := p1zbJL_dbar S hX hY τX
    R_sec := p1zbJR_dbar S hX hY τY
    L_ev := p1zbUEv_inl S hX hY τX
    R_ev := p1zbUEv_inr S hX hY τY
    L_or := p1zb_match_inl S hX hY τX τY wX hn
    R_or := p1zb_match_inr S hX hY τX τY wY hn
    cover := ?_
    weight := rfl
    points := p1zb_points_Z S hX hY
    sol := ?_ }⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨α, rfl⟩ := (p1zfUcat X.toP1zfPack Y.toP1zfPack).toGroupoidStr.surjective_π z
    obtain ⟨i | i, q, rfl⟩ := p1zfU_exists_pt α
    · exact Or.inl ⟨(p1g2Cat X.F).π ((p1g2Psi X.F i).obj q), rfl⟩
    · exact Or.inr ⟨(p1g2Cat Y.F).π ((p1g2Psi Y.F i).obj q), rfl⟩
  · intro α hα
    obtain ⟨β, ⟨f⟩⟩ := sX α hα
    obtain ⟨β', ⟨f'⟩⟩ := sY α hα
    exact ⟨β, β', ⟨f⟩, (p1zb_points_Z S hX hY β β').2 ⟨f.symm.trans f'⟩⟩

end Union

/-! ## 3. Models of small size -/

theorem P1zbTr.nat_dat {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H) {o : τ.Or} :
    τ.Nat o ↔ τ.dat.Nat o := Iff.rfl

/-- `p1zb_join` for two natural orientations. -/
theorem p1zb_join_natural {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
    (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) {HX : P1zbIn X} {HY : P1zbIn Y} (τX : P1zbTr X HX)
    (τY : P1zbTr Y HY) (sX : P1zfAll X.F) (sY : P1zfAll Y.F) {r : OrientationRep τX.dat.dbar}
    {r' : OrientationRep τY.dat.dbar} (h : τX.dat.IsNatural r) (h' : τY.dat.IsNatural r') :
    Nonempty (P1zbJoin τX.dat τY.dat r r') := by
  obtain ⟨oX, wX, nX, rfl⟩ := h
  obtain ⟨oY, wY, nY, rfl⟩ := h'
  exact p1zb_join S hX hY τX τY sX sY (τX.nat_dat.2 nX) (τY.nat_dat.2 nY) wX wY

/-- **Any two models of small size have the same Fredholm problem near the solutions.**  There is a
size `σ` such that

* there are models `M` of `W → Z` below `σ` for which `∂̄_J` is oriented and whose transitions are
  the pull-back of `(0,1)`-forms;
* for each such `M` there is exactly one natural orientation of `∂̄_J`;
* for any two of them, `M` and `M'`, there is a strong polyfold bundle with an sc-Fredholm section,
  evaluation maps and an orientation which contains the bundles of `M` and of `M'` with their
  sections `∂̄_J`, evaluation maps and natural orientations as open parts, and the common part of
  the two contains all solutions. -/
theorem p1zb_models : ∃ σ : P1faSize,
    (∃ M : P1fbModel, P1faFit σ M.F ∧ M.Oriented ∧ P1WiForms M) ∧
    (∀ M : P1fbModel, P1faFit σ M.F → P1WiForms M → ∃! r, M.dat.IsNatural r) ∧
    ∀ M M' : P1fbModel, P1faFit σ M.F → P1WiForms M → P1faFit σ M'.F → P1WiForms M' →
      ∀ r r', M.dat.IsNatural r → M'.dat.IsNatural r' →
        Nonempty (P1zbJoin M.dat M'.dat r r') := by
  obtain ⟨σ, ρ, S⟩ := p1zb_exists_sys
  obtain ⟨σ', H⟩ := p1zb_dat_of_model σ
  refine ⟨σ', p1wi_exists_model σ', fun M hM hG => ?_, fun M M' hM hG hM' hG' => ?_⟩
  · obtain ⟨X, hX, HX, τ, e, -⟩ := H M hM hG
    rw [← e]
    obtain ⟨o, n, w⟩ := τ.nat_exists S hX
    exact ⟨τ.dat.rep o w, ⟨o, w, n, rfl⟩, fun r hr =>
      τ.dat.isNatural_unique hr ⟨o, w, n, rfl⟩⟩
  · obtain ⟨X, hX, HX, τX, e, sX⟩ := H M hM hG
    obtain ⟨Y, hY, HY, τY, e', sY⟩ := H M' hM' hG'
    rw [← e, ← e']
    exact fun r r' h h' => p1zb_join_natural S hX hY τX τY sX sY h h'

/-- **The orientation `r` agrees with the natural orientation near the smooth chart**: `r` and the
natural orientation are given by families `o`, `o'` on the objects of the representative of `W → Z`
which agree over an open and closed saturated set of objects containing the smooth chart.  The image
of this set in `|Z|` is open and closed, so it contains the classes of all maps of the smooth chart
and their limits. -/
def P1zbDat.NearNatural (e : P1zbDat) (r : OrientationRep e.dbar) : Prop :=
  ∃ o w o' w', r = e.rep o w ∧ e.Nat o' ∧ ∃ A : Set (e.rep o w).a.S.A.Obj, IsClopen A ∧
    range (Sigma.mk (ULift.up P1GIdx.sm)) ⊆ A ∧
    (∀ φ : (e.rep o w).a.S.A.Mor, (e.rep o w).a.S.A.X.src φ ∈ A →
      (e.rep o w).a.S.A.X.tgt φ ∈ A) ∧
    ∀ x ∈ A, ∀ hs, (e.rep o w).o x hs = (e.rep o' w').o x hs

theorem P1zbDat.nearNatural (e : P1zbDat) (h : e.Oriented) (hn : ∃ r, e.IsNatural r) :
    e.NearNatural (e.orient h) := by
  obtain ⟨r, o', w', n, -⟩ := hn
  obtain ⟨o, w, k⟩ := e.orient_eq h
  exact ⟨o, w, o', w', k, n, e.agree w w'⟩

/-- **The orientation of a model and the natural one.**  For a model `M` of small size the
orientation `M.orient h` agrees with the natural orientation over an open and closed saturated set
of objects containing the smooth chart. -/
theorem p1zb_orient : ∃ σ : P1faSize, ∀ (M : P1fbModel) (h : M.Oriented), P1faFit σ M.F →
    P1WiForms M → M.dat.NearNatural (M.orient h) := by
  obtain ⟨σ, -, hσ, -⟩ := p1zb_models
  exact ⟨σ, fun M h hM hG => M.dat.nearNatural h (hσ M hM hG).exists⟩

end GWMemoir
