import GWMemoir.P1Zb5

/-!
# The comparison of the bundle charts of two families: pairs in one auxiliary family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Proposition 3.39 (p. 98), for two families of charts on the chosen tree charts.

* `P1zbSys σ ρ`: the sizes `σ` give all the conditions; **`p1zb_exists_sys`**;
  `P1zbAdm σ X`: the family `X` has radii below `σ` and the condition on `ε_N`;
* `p1zbW X H i`: the bundle chart with forms of the chart `i` of `X`;
* `p1zb_loc_sm`, `p1zb_loc_TT`, `p1zb_loc_TC`, `p1zb_loc_NC`, `p1zb_loc_CC`, **`p1zb_loc_NN`**: the
  comparison of the smooth chart of `X` with the nodal charts of `Y`, and of the pairs of nodal
  charts of `X` and `Y` which lie in an auxiliary family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The conditions -/

lemma p1zbDist_pos (c : p1Conf3) : 0 < p1zbDist c := by
  unfold p1zbDist
  rw [dist_pos]
  exact fun h => absurd (p1Pt_injective c h) (by decide)

/-- **The sizes `σ` give all the conditions** for every family below `σ`. -/
structure P1zbSys (σ : P1zbSz) (ρ : P1zfRho) : Prop where
  ok : ∀ X : P1zbFam, P1zbFit σ X.toP1zfPack → P1zbOK ρ X
  hemi : ∀ X : P1zbFam, P1zbFit σ X.toP1zfPack → P1bvgHemi X.F
  one : ∀ X : P1zbFam, P1zbFit σ X.toP1zfPack → ∀ (In : P1G2TransIn X.F)
    (h : Theorem_3_22 (p1g2UC X.F) (p1g2TD X.F In)) (i j : P1GIdx X.nN X.nT X.nC),
    P1zbLoc (p1zbB X In h i) (p1zbB X In h j)
  sep : ∀ c, P1zbNR c (σ.N c) (p1zbDist c / 16)

/-- **There are such sizes.** -/
theorem p1zb_exists_sys : ∃ σ ρ, P1zbSys σ ρ := by
  obtain ⟨ρ, h⟩ := p1zb_small_ok
  obtain ⟨σ, hσ⟩ := h.and (p1zb_small_hemi.and p1zb_small_one)
  have key : ∀ c, ∃ r > 0, P1zbNR c r (p1zbDist c / 16) := fun c =>
    p1es_exists_nRad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN
      (fun j => by rw [p1mob9_h1N j]; exact zero_le_one) c (div_pos (p1zbDist_pos c) (by norm_num))
  choose r hr H using key
  let σ' : P1zbSz := ⟨fun c => min (σ.N c) (r c), σ.T, σ.C, fun c => lt_min (σ.hN c) (hr c), σ.hT,
    σ.hC⟩
  have hle : ∀ X : P1zbFam, P1zbFit σ' X.toP1zfPack → P1zbFit σ X.toP1zfPack := fun X h =>
    ⟨fun s j => (h.rN s j).trans (min_le_left _ _), h.rT, h.rC⟩
  exact ⟨σ', ρ, fun X h => (hσ X (hle X h)).1, fun X h => (hσ X (hle X h)).2.1,
    fun X h => (hσ X (hle X h)).2.2, fun c => (H c).mono (min_le_right _ _)⟩

/-- **The conditions on a family**: radii below `σ`, and `ε_N < d(c₁, c₀)`. -/
structure P1zbAdm (σ : P1zbSz) (X : P1zbFam) : Prop where
  fit : P1zbFit σ X.toP1zfPack
  mid : P1zbMid X

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}

include S in
lemma P1zbSys.adm (hX : P1zbAdm σ X) : P1zfAdm ρ X.F := (S.ok X hX.fit).adm hX.mid

include S in
lemma P1zbSys.in (hX : P1zbAdm σ X) : P1zbIn X := (S.adm hX).in

/-- **The bundle chart with forms of the chart `i`** of the family `X`. -/
def p1zbW (X : P1zbFam) (H : P1zbIn X) (i : P1GIdx X.nN X.nT X.nC) : P1zbB p1zfd :=
  p1zbB X H.choose H.choose_spec i

include S in
theorem P1zbSys.loc (h : P1zbFit σ X.toP1zfPack) (H : P1zbIn X) (i j) :
    P1zbLoc (p1zbW X H i) (p1zbW X H j) := S.one X h _ _ i j

theorem p1zbW_good (H : P1zbIn X) (i) : (p1zbW X H i).Good := p1zbOf_good i

/-! ## 2. The pairs in an auxiliary family -/

section Pairs

variable (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

include S hX hY in
/-- **The smooth chart of `X` and the nodal charts of `Y`.** -/
theorem p1zb_loc_sm (i : P1GIdx Y.nN Y.nT Y.nC) (hi : i ≠ .sm) :
    P1zbLoc (p1zbW X HX .sm) (p1zbW Y HY i) := by
  have H := p1zb_in_auxS (S.adm hX) (S.adm hY)
  have h := S.loc (X := X.auxS Y) ⟨hY.fit.rN, hY.fit.rT, hY.fit.rC⟩ H .sm i
  have e1 : p1zbW (X.auxS Y) H .sm = p1zbW X HX .sm := by p1ord_kernel_rfl
  have e2 : p1zbW (X.auxS Y) H i = p1zbW Y HY i := by
    rcases i with _ | ⟨s, j⟩ | j | ⟨s, j⟩
    · exact absurd rfl hi
    · p1ord_kernel_rfl
    · p1ord_kernel_rfl
    · p1ord_kernel_rfl
  rwa [e1, e2] at h

include S hX hY in
/-- **Two charts at `D₁₂₃`.** -/
theorem p1zb_loc_TT (j : Fin X.nT) (j' : Fin Y.nT) :
    P1zbLoc (p1zbW X HX (.T j)) (p1zbW Y HY (.T j')) := by
  have H := p1zb_in_auxTT (S.adm hX) (S.adm hY) j j'
  have h := S.loc (X := X.auxTT Y j j') ⟨fun _ => Fin.rec0,
    Fin.forall_fin_two.2 ⟨hX.fit.rT j, hY.fit.rT j'⟩, fun _ => Fin.rec0⟩ H (.T (0 : Fin 2))
    (.T (1 : Fin 2))
  have e1 : p1zbW (X.auxTT Y j j') H (.T (0 : Fin 2)) = p1zbW X HX (.T j) := by p1ord_kernel_rfl
  have e2 : p1zbW (X.auxTT Y j j') H (.T (1 : Fin 2)) = p1zbW Y HY (.T j') := by p1ord_kernel_rfl
  rwa [e1, e2] at h

include S hX hY in
/-- **A chart at `D₁₂₃` and a corner chart.** -/
theorem p1zb_loc_TC (j : Fin X.nT) (s : Fin 3) (j' : Fin Y.nC) :
    P1zbLoc (p1zbW X HX (.T j)) (p1zbW Y HY (.C s j')) := by
  have H := p1zb_in_auxTC (S.adm hX) (S.adm hY)
  have h := S.loc (X := X.auxTC Y) ⟨fun _ => Fin.rec0, hX.fit.rT, hY.fit.rC⟩ H (.T j) (.C s j')
  have e1 : p1zbW (X.auxTC Y) H (.T j) = p1zbW X HX (.T j) := by p1ord_kernel_rfl
  have e2 : p1zbW (X.auxTC Y) H (.C s j') = p1zbW Y HY (.C s j') := by p1ord_kernel_rfl
  rwa [e1, e2] at h

include S hX hY in
/-- **A ghost-bubble chart and a corner chart.** -/
theorem p1zb_loc_NC (s : Fin 3) (j : Fin X.nN) (s' : Fin 3) (j' : Fin Y.nC) :
    P1zbLoc (p1zbW X HX (.N s j)) (p1zbW Y HY (.C s' j')) := by
  have H := p1zb_in_auxNC (S.adm hX) (S.adm hY)
  have h := S.loc (X := X.auxNC Y) ⟨hX.fit.rN, Fin.rec0, hY.fit.rC⟩ H (.N s j) (.C s' j')
  have e1 : p1zbW (X.auxNC Y) H (.N s j) = p1zbW X HX (.N s j) := by p1ord_kernel_rfl
  have e2 : p1zbW (X.auxNC Y) H (.C s' j') = p1zbW Y HY (.C s' j') := by p1ord_kernel_rfl
  rwa [e1, e2] at h

include S hX hY in
/-- **Two corner charts.** -/
theorem p1zb_loc_CC (s : Fin 3) (j : Fin X.nC) (s' : Fin 3) (j' : Fin Y.nC) :
    P1zbLoc (p1zbW X HX (.C s j)) (p1zbW Y HY (.C s' j')) := by
  have H := p1zb_in_auxCC (S.adm hX) (S.adm hY) j j'
  have h := S.loc (X := X.auxCC Y j j') ⟨fun _ => Fin.rec0, Fin.rec0,
    fun s => Fin.forall_fin_two.2 ⟨hX.fit.rC s j, hY.fit.rC s j'⟩⟩ H (.C s (0 : Fin 2))
    (.C s' (1 : Fin 2))
  have e1 : p1zbW (X.auxCC Y j j') H (.C s (0 : Fin 2)) = p1zbW X HX (.C s j) := by
    p1ord_kernel_rfl
  have e2 : p1zbW (X.auxCC Y j j') H (.C s' (1 : Fin 2)) = p1zbW Y HY (.C s' j') := by
    p1ord_kernel_rfl
  rwa [e1, e2] at h

include S in
/-- **The centres of two ghost-bubble charts with isomorphic objects** have comparable distances
`d(c₀, c₂)`. -/
theorem p1zb_NN_dist (hX : P1zbFit σ X.toP1zfPack) (hY : P1zbFit σ Y.toP1zfPack) (s : Fin 3)
    (j : Fin X.nN) (j' : Fin Y.nN) (q : (p1g2Psi X.F (.N s j)).O) (q' : (p1g2Psi Y.F (.N s j')).O)
    (h : Nonempty (StableMap.Iso (p1zfo X.F (.N s j) q) (p1zfo Y.F (.N s j') q'))) :
    |p1zbDist (X.E.cN s j) - p1zbDist (Y.E.cN s j')| <
      (p1zbDist (X.E.cN s j) + p1zbDist (Y.E.cN s j')) / 8 := by
  obtain ⟨f⟩ := h
  have nX := (S.sep (X.E.cN s j)).mono (hX.rN s j)
  have nY := (S.sep (Y.E.cN s j')).mono (hY.rN s j')
  have a := fun i => p1es_N_ev X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN X.E.hG X.E.hσ
    X.E.CT.hδ0 isCutoff_stdCutoff s (X.E.hRN s j) (X.E.hSN s j) X.E.h1 nX q i
  have b := fun i => p1es_N_ev Y.E.hA Y.E.CT.δ Y.E.CT.h0 Y.E.CT.hmono Y.E.hDN Y.E.hG Y.E.hσ
    Y.E.CT.hδ0 isCutoff_stdCutoff s (Y.E.hRN s j') (Y.E.hSN s j') Y.E.h1 nY q' i
  have a1 := a (p1NMain s)
  have a2 := a (p1NGhost s 0)
  have b1 := b (p1NMain s)
  have b2 := b (p1NGhost s 0)
  rw [if_pos rfl] at a1 b1
  rw [if_neg (p1es_ghost0_ne_main s)] at a2 b2
  have e := fun i => p1es_iso_marked f i
  replace b1 : dist ((p1zfo X.F (.N s j) q).u ((p1zfo X.F (.N s j) q).dom.marked (p1NMain s)))
      (p1Pt (Y.E.cN s j') 0) < p1zbDist (Y.E.cN s j') / 16 := by
    rw [← e (p1NMain s)]; exact b1
  replace b2 : dist ((p1zfo X.F (.N s j) q).u ((p1zfo X.F (.N s j) q).dom.marked
      (p1NGhost s 0))) (p1Pt (Y.E.cN s j') 2) < p1zbDist (Y.E.cN s j') / 16 := by
    rw [← e (p1NGhost s 0)]; exact b2
  replace a1 : dist ((p1zfo X.F (.N s j) q).u ((p1zfo X.F (.N s j) q).dom.marked (p1NMain s)))
      (p1Pt (X.E.cN s j) 0) < p1zbDist (X.E.cN s j) / 16 := a1
  replace a2 : dist ((p1zfo X.F (.N s j) q).u ((p1zfo X.F (.N s j) q).dom.marked
      (p1NGhost s 0))) (p1Pt (X.E.cN s j) 2) < p1zbDist (X.E.cN s j) / 16 := a2
  have t0 := dist_triangle_left (p1Pt (X.E.cN s j) 0) (p1Pt (Y.E.cN s j') 0)
    ((p1zfo X.F (.N s j) q).u ((p1zfo X.F (.N s j) q).dom.marked (p1NMain s)))
  have t2 := dist_triangle_left (p1Pt (X.E.cN s j) 2) (p1Pt (Y.E.cN s j') 2)
    ((p1zfo X.F (.N s j) q).u ((p1zfo X.F (.N s j) q).dom.marked (p1NGhost s 0)))
  have t := dist_dist_dist_le (p1Pt (X.E.cN s j) 0) (p1Pt (X.E.cN s j) 2)
    (p1Pt (Y.E.cN s j') 0) (p1Pt (Y.E.cN s j') 2)
  rw [Real.dist_eq] at t
  change |p1zbDist (X.E.cN s j) - p1zbDist (Y.E.cN s j')| ≤ _ at t
  linarith

include S hX hY in
/-- **Two ghost-bubble charts at one main component.** -/
theorem p1zb_loc_NN (s : Fin 3) (j : Fin X.nN) (j' : Fin Y.nN) :
    P1zbLoc (p1zbW X HX (.N s j)) (p1zbW Y HY (.N s j')) := by
  intro q q' hi
  have hd := p1zb_NN_dist S hX.fit hY.fit s j j' q q' hi
  set m := p1zbDist (X.E.cN s j) with hm
  set m' := p1zbDist (Y.E.cN s j') with hm'
  have p := p1zbDist_pos (X.E.cN s j)
  have p' := p1zbDist_pos (Y.E.cN s j')
  rw [abs_lt] at hd
  have nX := (S.sep (X.E.cN s j)).mono (hX.fit.rN s j)
  have nY := (S.sep (Y.E.cN s j')).mono (hY.fit.rN s j')
  have h1 : P1zbNR (X.E.cN s j) (X.E.rN s j) (max m m' / 16) := fun t x hx i =>
    (nX t x hx i).trans_le (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
  have h2 : P1zbNR (Y.E.cN s j') (Y.E.rN s j') (max m m' / 16) := fun t x hx i =>
    (nY t x hx i).trans_le (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
  have h3 : 4 * (max m m' / 16) ≤ m := by
    have : max m m' ≤ 4 * m := max_le (by linarith) (by linarith [hd.1, hd.2])
    linarith
  have h4 : 4 * (max m m' / 16) ≤ m' := by
    have : max m m' ≤ 4 * m' := max_le (by linarith [hd.1, hd.2]) (by linarith)
    linarith
  have aX : P1zbAdm σ (X.auxN s j) := ⟨⟨fun _ _ => hX.fit.rN s j, Fin.rec0, fun _ => Fin.rec0⟩,
    fun _ _ => hX.mid s j⟩
  have aY : P1zbAdm σ (Y.auxN s j') := ⟨⟨fun _ _ => hY.fit.rN s j', Fin.rec0, fun _ => Fin.rec0⟩,
    fun _ _ => hY.mid s j'⟩
  let Z := X.auxNN Y s j j' _ ⟨h1, h2⟩ ⟨h3, h4⟩
  have H : P1zbIn Z := p1zb_in_auxNN (S.adm aX) (S.adm aY)
  have h := S.loc (X := Z) ⟨fun _ => Fin.forall_fin_two.2 ⟨hX.fit.rN s j, hY.fit.rN s j'⟩,
    Fin.rec0, fun _ => Fin.rec0⟩ H (.N s (0 : Fin 2)) (.N s (1 : Fin 2))
  have e1 : p1zbW Z H (.N s (0 : Fin 2)) = p1zbW X HX (.N s j) := by p1ord_kernel_rfl
  have e2 : p1zbW Z H (.N s (1 : Fin 2)) = p1zbW Y HY (.N s j') := by p1ord_kernel_rfl
  rw [e1, e2] at h
  exact h q q' hi

end Pairs

end GWMemoir
