import GWMemoir.P1Kt4
import GWMemoir.P1Kc2

/-!
# The levels of the space of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.7 (p. 7), for genus
`0`, three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`: the `m`-th level of `Z` consists of the
classes of the stable maps `u` of class `(m + 3, δ_m)`.

The class `(k, δ)` of a map is read as in `GWMemoir.StableMap`: `H^k_loc` off the nodal points, and
`(k, δ)` in holomorphic polar coordinates at every nodal point (`GWMemoir.P1jcReg`).

* `p1ktCls m α`: the stable map `α` is of class `(3 + m, δ_m)`; **`p1ktCls_iso`**: isomorphic stable
  maps have the same class, `p1ktCls_zero`: every object is of class `(3, δ₀)`;
* `p1kt_fam_sm`, `p1kt_fam_N`, `p1kt_fam_T`, `p1kt_fam_C`: in a chart of each of the four kinds a
  point with gluing parameter `0` is on level `m` if and only if its map is of this class;
* **`p1kt_rep`**: every object is isomorphic to the map of such a point;
* **`p1kt_fam_level`**: in every chart of the family and at every point, with any gluing parameters,
  the point is on level `m` if and only if its map is of class `(3 + m, δ_m)`;
* **`p1kt_orbit_level`**: the same for the classes in `Z` and for all transition data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)
open GroupoidalCategory.BasicConstruction

/-! ## 1. The class of a stable map -/

section Cls

/-- **The regularity `(k, δ)` is carried by isomorphisms** of noded surfaces. -/
theorem p1kt_reg_iso {n : ℕ} {X Y : NodalSurface n} (f : X.Iso Y) {v : Y.S → S2} {k : ℕ} {δ : ℝ}
    (h : P1jcReg Y k δ v) : P1jcReg X k δ fun x => v (f.φ x) where
  continuous := h.continuous.comp f.φ.continuous
  nodal p hp x hx := p1hc_isClassNear_comp f
    (h.nodal (Sym2.map f.φ p) (f.nodes ▸ mem_image_of_mem _ hp) _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩))
  regular x hx := p1hc_isHlocNear_comp f h.continuous (h.regular _ fun p hp hxp => by
    rw [← f.nodes] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨y, hy, e⟩ := Sym2.mem_map.1 hxp
    exact hx q hq (f.φ.injective e ▸ hy))

/-- **The stable map `α` is of class `(3 + m, δ_m)`**: `H^{3+m}_loc` off the nodal points, and of class
`(3 + m, δ_m)` at them, with the weights `p1mob8CT.δ`. -/
def p1ktCls (m : ℕ) (α : StableMap omS2 3 3 p1zfd) : Prop :=
  P1jcReg α.dom (3 + m) (p1mob8CT.δ m) α.u

/-- **The class does not depend on the representative.** -/
theorem p1ktCls_iso {m : ℕ} {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β) :
    p1ktCls m α ↔ p1ktCls m β := by
  constructor
  · intro h
    have h1 := p1kt_reg_iso f.φ.symm h
    have e : (fun x => α.u (f.φ.symm.φ x)) = β.u :=
      funext fun x => (f.comm _).symm.trans (congrArg β.u (f.φ.φ.apply_symm_apply x))
    rw [e] at h1
    exact h1
  · intro h
    have h1 := p1kt_reg_iso f.φ h
    have e : (fun x => β.u (f.φ.φ x)) = α.u := funext fun x => f.comm x
    rw [e] at h1
    exact h1

/-- Every stable map of the space is of class `(3, δ₀)`. -/
theorem p1ktCls_zero (α : StableMap omS2 3 3 p1zfd) : p1ktCls 0 α :=
  ⟨α.continuous, α.nodal, α.regular⟩

/-- The class of a map known up to an equality of the domains. -/
lemma p1ktCls_of_heq {m : ℕ} {α : StableMap omS2 3 3 p1zfd} {X : NodalSurface 3} {v : X.S → S2}
    (h : α.dom = X ∧ HEq α.u v) : p1ktCls m α ↔ P1jcReg X (3 + m) (p1mob8CT.δ m) v := by
  obtain ⟨X', u, _⟩ := α
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  subst h1
  cases h2
  exact Iff.rfl

end Cls

/-! ## 2. The points over the gluing parameter `0` -/

section Zero

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **The charts at the smooth centres.** -/
theorem p1kt_fam_sm (u : P1hsSm) (R : ℝ) (hR : 0 < R) (m : ℕ)
    (z : (p1hiFam (B := B) (Q := Q) (.sm u R hR)).O) :
    z ∈ (p1hiFam (B := B) (Q := Q) (.sm u R hR)).P.levelSet m ↔
      p1ktCls m ((p1hiFam (B := B) (Q := Q) (.sm u R hR)).obj z).1 :=
  p1kt_sm_level (p1hiCen u).C hR m z

/-- **The charts with one node**, over `a = 0`. -/
theorem p1kt_fam_N (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D) (m : ℕ)
    (x : p1hfO (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D) (hx : x.1.1 = 0) :
    (ULift.up x : (p1hiFam (Q := Q) (.N D h hc hq)).O) ∈
        (p1hiFam (Q := Q) (.N D h hc hq)).P.levelSet m ↔ p1ktCls m (p1hfObj h x) := by
  refine (p1kt_level_retract _ _ m (ULift.up x)).trans ?_
  refine (p1kt_level_parDom (V := ℂ) m x.1).trans ?_
  refine (p1kt_two_level (p1nb_isStdNeck B.CN) (p1nb_glueCharts B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) D.A m (B.CN.hδ m) x.1.2).trans ?_
  refine Iff.trans ?_ (p1ktCls_of_heq (p1hfObj_zero_dom_u h x hx)).symm
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- **The charts at a triple point**, over `a = 0`, for every position `κ` of the marked point. -/
theorem p1kt_fam_T (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D) (m : ℕ)
    (z : p1hgO B.CT isCutoff_stdCutoff D) (hz : z.1.1.2 = 0) :
    (ULift.up z : (p1hiFam (Q := Q) (.T D h hc hq)).O) ∈
        (p1hiFam (Q := Q) (.T D h hc hq)).P.levelSet m ↔
      p1ktCls m (p1hgObj h (p1hgParC B.T_hle B.T_hE z)) := by
  refine (p1kt_level_retract _ _ m (ULift.up z)).trans ?_
  refine (p1kt_level_parDom (V := ℂ × (Fin sphTree2.k → ℂ)) m z.1).trans ?_
  have h1 := p1kt_two_level (p1nb_isStdNeck B.CT) (p1nb_glueCharts B.CT) B.CT.δ B.CT.h0 B.CT.hmono
    (p1nb_dense B.CT) D.A m (B.CT.hδ m) (p1nbIncl B.CT B.T_hle z.1.2)
  refine ((mem_range_toBase_ofSubspace _ _ m z.1.2).trans ?_).trans (h1.trans ?_)
  · rw [← p1nbIncl_val B.CT B.T_hle]
    exact (mem_range_toBase_ofSubspace _ _ m _).symm
  · refine Iff.trans ?_ (p1ktCls_of_heq (p1hgObj_zero_dom_u h (p1hgParC B.T_hle B.T_hE z)
      (congrFun hz p1nbJ))).symm
    exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- **The charts on the chain of three spheres**, over `a = 0`. -/
theorem p1kt_fam_C (D : P1hhDat) (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
    (hc : P1hiCc B D.r) (hq : Q.QC D) (m : ℕ)
    (q : p1hhO B.CC isCutoff_stdCutoff D) (h0 : q.1.1 = 0) :
    (ULift.up q : (p1hiFam (Q := Q) (.C D h hl hc hq)).O) ∈
        (p1hiFam (Q := Q) (.C D h hl hc hq)).P.levelSet m ↔ p1ktCls m (p1hhObj h q) := by
  refine (p1kt_level_retract _ _ m (ULift.up q)).trans ?_
  refine (p1kt_level_parDom (V := ℂ × ℂ) m q.1).trans ?_
  refine (p1kt_nt_level B.CC D.A m q.1.2).trans ?_
  have e := p1hhObj_dom_u_00 h q (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  refine Iff.trans ?_ (p1ktCls_of_heq e).symm
  rw [p1hhU, B.C_hL]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

end Zero

/-! ## 3. All points -/

section All

variable (B : P1hiBase) (Q : P1hiExt B)

/-- **Every stable map of the space is isomorphic to the map of a point of a chart of the family at
which the level is read from the class of the map**: a point of a chart at a smooth centre, or a point
with gluing parameter `0` of a chart of the kind of the map. -/
theorem p1kt_rep (α : p1hmZCat.Obj) : ∃ (i : P1hiIdx B Q) (x : (p1hiFam i).O),
    Nonempty (StableMap.Iso α.1 ((p1hiFam i).obj x).1) ∧
    ∀ m, x ∈ (p1hiFam i).P.levelSet m ↔ p1ktCls m ((p1hiFam i).obj x).1 := by
  obtain ⟨u, hu⟩ := p1hs_countable
  obtain ⟨rN, hrN, hNc⟩ := p1hi_exists_Nc B
  obtain ⟨rT, hrT, hTc⟩ := p1hi_exists_Tc B
  obtain ⟨rC, hrC, hCc⟩ := p1hi_exists_Cc B
  have qN := (p1hiSmN_of_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (Q := P1hiNc B) hrN fun r _ h => hNc r h).and _ _ _ _ _ Q.smN
  have qT := (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hrT one_pos fun r t _ h _ h' =>
    hTc r h t h').and _ Q.smT
  have qC := (p1hiSmC_of_rad B.CC (Q := P1hiCc B) hrC fun r _ h => hCc r h).and _ Q.smC
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  cases t with
  | sm =>
    have hn : α.1.dom.nodes = ∅ := by
      obtain ⟨D, x₀, hd, U, ⟨F⟩⟩ := ht
      cases hd
      have h1 := F.φ.nodes
      have h2 : (U.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
      rw [h2] at h1
      exact image_eq_empty.1 h1
    obtain ⟨n, m, z, hz⟩ := hu p1zfd α.1 hg hn hc p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    exact ⟨.sm (u n) (m + 1) (Nat.cast_add_one_pos m), z, hz, fun k => p1kt_fam_sm _ _ _ k z⟩
  | nod s =>
    obtain ⟨TN, -, okN, covN⟩ := p1hi_countable_nod (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff
      (fun j => (B.N_h1 j).ge) (B.CN.hδ 0) qN
    obtain ⟨D, hD, h, x, -, h0, hx⟩ := covN ht
    exact ⟨.N D h (okN _ hD).2.1 (okN _ hD).2.2, ULift.up x, hx, fun k =>
      p1kt_fam_N D h _ _ k x h0⟩
  | trip =>
    obtain ⟨TT, -, okT, covT⟩ := p1hi_countable_trip B.CT B.T_hle B.T_hσ B.T_hE B.T_h1
      isCutoff_stdCutoff qT
    obtain ⟨D, hD, h, x, h0, hx⟩ := covT ht
    exact ⟨.T D h (okT _ hD).2.1 (okT _ hD).2.2, ULift.up x, hx, fun k =>
      p1kt_fam_T D h _ _ k x h0⟩
  | chain s =>
    obtain ⟨TC, -, okC, covC⟩ := p1hi_countable_chain B.CC B.C_hL B.C_hσ isCutoff_stdCutoff qC
    obtain ⟨D, hD, h, x, -, h0, hx⟩ := covC ht
    exact ⟨.C D h (okC _ hD).2.1 (okC _ hD).2.2.1 (okC _ hD).2.2.2, ULift.up x, hx, fun k =>
      p1kt_fam_C D h _ _ _ k x h0⟩

variable {B Q}

/-- **The levels in every chart.**  Let `i` be a chart of the family `p1hiFam` and `x` a point of its
parameter set `O`, with any gluing parameters.  Then `x` is on level `m` of the M-polyfold `O` if and
only if the stable map `Ψ_i(x)` is of class `(3 + m, δ_m)`.  The hypothesis is the bound `P1kcNk` of the
radii at the second node of the chain, under which the transition maps are sc-smooth; it holds for the
families `p1kcExt B` and `p1kdAll B`. -/
theorem p1kt_fam_level (hQ : P1kcNk Q) (m : ℕ) (i : P1hiIdx B Q) (x : (p1hiFam i).O) :
    x ∈ (p1hiFam i).P.levelSet m ↔ p1ktCls m ((p1hiFam i).obj x).1 := by
  obtain ⟨-, -, -, -, -, -, ⟨T⟩, -, -⟩ := p1kc_structure hQ
  obtain ⟨j, y, ⟨f⟩, hy⟩ := p1kt_rep B Q ((p1hiFam i).obj x)
  refine Iff.trans ?_ ((hy m).trans (p1ktCls_iso f).symm)
  let U := p1hmUC (p1hiFam (B := B) (Q := Q))
  let Ψ : U.Unif := ⟨p1hiFam i, (p1hiFam i).obj x, i, rfl, ⟨x, rfl⟩⟩
  let Ψ' : U.Unif := ⟨p1hiFam j, (p1hiFam j).obj y, j, rfl, ⟨y, rfl⟩⟩
  exact (basicOf U T).mem_levelSet_iff_of_π_eq (Ψ := Ψ) (Ψ' := Ψ') (q := x) (q' := y)
    (p1hm_π_iff.2 ⟨f⟩) m

/-- **The levels of `Z`.**  For all transition data, the class `[α]` in `Z` is on level `m`, that is, it
is the class of a point of level `m` in some chart, if and only if the stable map `α` is of class
`(3 + m, δ_m)`. -/
theorem p1kt_orbit_level (hQ : P1kcNk Q)
    (T : (p1hmUC (p1hiFam (B := B) (Q := Q))).TransitionData) (m : ℕ) (α : p1hmZCat.Obj) :
    (basicOf _ T).IsLevelClass m (p1hmZCat.π α) ↔ p1ktCls m α.1 := by
  constructor
  · rintro ⟨⟨Ψ, hΨ⟩, q, hq, e⟩
    obtain ⟨β, i, hi, -⟩ := id hΨ
    subst hi
    obtain ⟨f⟩ := p1hm_π_iff.1 e
    exact (p1ktCls_iso f).1 ((p1kt_fam_level hQ m i q).1 hq)
  · intro h
    obtain ⟨i, x, ⟨f⟩, hx⟩ := p1kt_rep B Q α
    exact ⟨⟨p1hiFam i, (p1hiFam i).obj x, i, rfl, ⟨x, rfl⟩⟩, x, (hx m).2 ((p1ktCls_iso f).1 h),
      p1hm_π_iff.2 ⟨f.symm⟩⟩

end All

end GWMemoir
