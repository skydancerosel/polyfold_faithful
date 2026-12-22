import GWMemoir.P1Fin7

/-!
# The normal forms of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])` lie in the charts of a family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
genus `0`, three marked points and `Q = S² = ℙ¹`, `J = jStd`.  The space `Z` of
`GWMemoir.P1Glob2Cover` is the full subcategory `p1g2Cat D` of stable maps on the images of the
charts of a family `D : P1GData2`.  The normal forms of the solutions are those of `GWMemoir.P1Cls2`
and `GWMemoir.P1Cls4`: the Möbius maps `M_p` on `S²`; `M_c` on the main sphere with one constant
ghost sphere carrying the node and two marked points; `M_c` with one constant ghost sphere carrying
the node and three marked points, of cross-ratio `κ`; and `M_c` with a chain of two constant ghost
spheres.  Here every stable map in one of these normal forms is isomorphic to an object of `Z`.
The statements use the charts only, not the polyfold structure or the Fredholm section.

## Main results

* `p1so_sm`: the smooth normal form, for every family;
* `p1so_N_obj`, `p1so_T_obj`, `p1so_C_obj`, `p1so_C_pt`: the normal forms and the values of the
  holomorphic objects of the nodal charts;
* **`p1so_N`**: the normal form with one ghost sphere and two marked points on it, for a family
  whose corner charts reach the pairs of values near the diagonal (`P1IjNear`);
* **`p1so_T`**, **`p1so_CNF`**, **`p1so_DNF`**: the normal forms over the small diagonal, for every
  family `F : P1FinFam`;
* **`p1so_nf_mem`**: every stable map with `P1ClsNF` or `P1ClsDNF` is isomorphic to an object of
  `p1g2Cat F.D`, for every `F : P1FinFam` with `P1IjNear F.D`; **`p1so_small_nf_mem`**: for all
  families with small sizes (`P1faSmall`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Stable maps isomorphic to an object of a family -/

section Mem

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The stable map of a point `y` of the chart `i`. -/
def p1soObj (i : P1GIdx nN nT nC) (y : (p1g2Psi D i).O) : StableMap omS2 3 3 D.d :=
  ((p1g2Psi D i).obj y).1

/-- **`α` is isomorphic to an object of the family**: there are a chart `i` and a point `y` of it
such that `α` is isomorphic to the stable map of `y`. -/
def P1soMem (α : StableMap omS2 3 3 D.d) : Prop :=
  ∃ (i : P1GIdx nN nT nC) (y : (p1g2Psi D i).O), Nonempty (α.Iso (p1soObj D i y))

variable {D}

/-- `P1soMem` for `α` isomorphic to a stable map with `P1soMem`. -/
theorem P1soMem.of_iso {α β : StableMap omS2 3 3 D.d} (f : α.Iso β) (h : P1soMem D β) :
    P1soMem D α := by
  obtain ⟨i, y, ⟨g⟩⟩ := h
  exact ⟨i, y, ⟨f.trans g⟩⟩

variable (D)

/-- **`P1soMem` in terms of the category `Z = p1g2Cat D`**: `α` is isomorphic to an object
of it. -/
theorem p1so_mem_iff (α : StableMap omS2 3 3 D.d) :
    P1soMem D α ↔ ∃ β : (p1g2Cat D).Obj, Nonempty (α.Iso β.1) := by
  constructor
  · rintro ⟨i, y, h⟩
    exact ⟨(p1g2Psi D i).obj y, h⟩
  · rintro ⟨⟨β, hβ⟩, h⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hβ
    obtain ⟨y, hy⟩ := p1g2_hsurj D i ⟨β, hi⟩
    refine ⟨i, y, ?_⟩
    have e : p1soObj D i y = β := congrArg Subtype.val hy
    rw [e]; exact h

/-- **The smooth normal form lies in the smooth chart**, for every family. -/
theorem p1so_sm {α : StableMap omS2 3 3 D.d} {p : p1Conf3} (h : P1ClsSmNF α p) : P1soMem D α :=
  ⟨.sm, p1inpSm D p, p1cls_iso_sm h (p1inp_sm_nf D p)⟩

end Mem

/-! ## 2. The holomorphic objects of the nodal charts -/

section Charts

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The object of `N_{s,j}` over `a = 0` with the section `ζ_w`** is in the normal form
`P1ClsNNF s` at `M_c(P(w))`. -/
theorem p1so_N_obj (NF : P1GBNFit D) (s : Fin 3) (j : Fin nN) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad NF.C p1intFam) (y : (p1g2Psi D (.N s j)).O) (ha : y.down.1.1 = 0)
    (hη : p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.down.1.2 = p1intζ w) :
    P1ClsNNF (p1soObj D (.N s j) y) s (p1intQ (D.cN s j) (p1intP w)) := by
  have hU : p1NMap0 p1NLoc (D.cN s j) (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.down.1.2) =
      p1NCentreU (p1intQ (D.cN s j) (p1intP w)) := by
    rw [hη]; exact p1int_map0 NF.C (D.cN s j) hw
  change P1ClsNNF (p1nfObj s (D.hRN s j) y.down) s _
  rw [p1nfObj_of_zero s (D.hRN s j) y.down ha]
  exact ⟨NodalSurface.Iso.refl _, fun x => (congrFun hU x).symm⟩

/-- **The object of `T_j` at `(κ - κ_j, 0, ζ_w)`** is in the normal form `P1ClsTNF λ_j κ`. -/
theorem p1so_T_obj (j : Fin nT) {κ : ℂ} (hκ : κ ∈ D.ΛT j) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad D.CT p1inuFamT) (hz : ‖p1inuZT D.CT w‖ < D.rT j) :
    P1ClsTNF (p1soObj D (.T j) (p1inuTPt j hκ hw hz)) (D.lT j) κ (D.hΛT j hκ)
      (p1intQ (D.cT j) (p1inuPT w)) := by
  set y := p1inuTPt j hκ hw hz with hy
  have hu : p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1nbIncl D.CT D.hle (p1tuPt (p1t1In y.down)).1.2)) =
      p1NCentreU (p1intQ (D.cT j) (p1inuPT w)) := by
    change p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1nbIncl D.CT D.hle (p1inuEtaT D.CT D.hEc hw))) = _
    rw [p1inuEtaT_eta D.CT D.hle D.hEc hw]
    exact p1inu_map0T D.CT (D.cT j) hw
  have ha0 : (p1tuPt (p1t1In y.down)).1.1 p1nbJ = 0 := rfl
  refine p1inu_TNF_of (h := p1tuLam (D.hΛT j) (p1t1In y.down)) (D.hΛT j hκ)
    (add_sub_cancel (D.κT j) κ) ?_
  exact p1inu_TNF_NT D.CT D.hle isCutoff_stdCutoff (p1tuLam (D.hΛT j) (p1t1In y.down))
    (D.hRT j) (p1tuPt (p1t1In y.down)) (p1tuPt_lt _) ha0 hu

/-- **The object of `C_{s,j}` at `((0, a₂), ζ_w)`** is in the normal form `P1ClsC0NF s a₂`. -/
theorem p1so_C_obj (hσ : P1gcSig D.CC) (s : Fin 3) (j : Fin nC) {a₂ : ℂ}
    (ha : ‖a₂‖ < p1invRa D.CC) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad D.CC p1inuFamT)
    (hz : ‖p1invZC D.CC w‖ < D.rC s j) :
    P1ClsC0NF (p1soObj D (.C s j) (p1invCPt hσ s j ha hw hz)) s a₂
      (p1intQ (D.κC s j) (p1inuPT w)) := by
  set y := p1invCPt hσ s j ha hw hz with hy
  set b := p1intQ (D.κC s j) (p1inuPT w) with hb
  have hη : ntocEta D.CC (p1cuPt y.down).1.2 = p1invζC w := p1invEtaC_eta D.CC hσ hw
  have h₁ : (p1cuPt y.down).1.1.1 = 0 := rfl
  by_cases h₂ : a₂ = 0
  · have h₂' : (p1cuPt y.down).1.1.2 = 0 := h₂
    have hu : p1CMapE00 D.CC (D.κC s j) (p1cuPt y.down).1.2 =
        fun x => p1Mob b (ntCentre3.fold x) := by
      change p1CMap00 D.CC.L (D.κC s j) (ntocEta D.CC (p1cuPt y.down).1.2) = _
      rw [hη, p1inv_map00 D.CC D.hL (D.κC s j) hw]
    obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau s))
      (p1CObj_of_00 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂')
      (p1CObj_forget (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) (p1cdTau s))
    have e' : p1soObj D (.C s j) y = _ := e
    rw [e']
    exact Or.inl ⟨h₂, NodalSurface.Iso.refl _, fun x => (congrFun hu x).symm⟩
  · have h₂' : (p1cuPt y.down).1.1.2 ≠ 0 := h₂
    have hu : p1CMap01 D.CC.L (D.κC s j) stdCutoff a₂ (ntocEta D.CC (p1cuPt y.down).1.2) =
        p1NCentreU b := by
      rw [hη, p1inv_map01 D.CC D.hL (D.κC s j) hw]
    obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau s))
      (p1CObj_of_01 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂')
      (p1CObj_forget (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) (p1cdTau s))
    have e' : p1soObj D (.C s j) y = _ := e
    rw [e']
    exact Or.inr ⟨h₂, p1co_half₂ (p1cuPt y.down), NodalSurface.Iso.refl _,
      fun x => (congrFun hu x).symm⟩

/-- **The object of `C_{s,j}` at `(a, π_a V(w, a))`, `a₁ ≠ 0`, is holomorphic and has the marked
values `p1ijVal`** at the parameters `(w, a)`. -/
theorem p1so_C_pt (hσ : P1gcSig D.CC) {m₁ : ℝ} (hR : P1cecRad D.CC.A m₁) (s : Fin 3)
    (j : Fin nC) {w : Fin 4 → ℝ} {a : ℂ × ℂ}
    (h : P1ijSm D.CC isCutoff_stdCutoff hR w a) (ha₁ : a.1 ≠ 0)
    (hX : p1ijX hR w a ∈ p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) :
    (p1soObj D (.C s j) (p1ijCPt hR s j hX)).IsHolomorphic jStd ∧
      p1cptCP s (p1cmObjEv (p1soObj D (.C s j) (p1ijCPt hR s j hX))) =
        p1ijVal (D.κC s j) (w, a) := by
  set y := p1ijCPt hR s j hX with hy
  set b := p1intQ (D.κC s j) (p1inuPT w) with hb
  have hA : ‖a‖ < ntSpA1 D.CC := ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 hX).1
  have hmob : ∀ z, p1Mob (D.κC s j) (p1Mob (p1inuPT w) z) = p1Mob b z := fun z => by
    rw [hb, p1intQ_mob]; rfl
  constructor
  · have hdb : (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down)).dbar jStd = 0 := by
      have h₁ : (p1cuPt y.down).1.1.1 ≠ 0 := ha₁
      by_cases h₂ : a.2 = 0
      · have h₂' : (p1cuPt y.down).1.1.2 = 0 := h₂
        rw [p1CObj_of_10 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂']
        funext z
        refine p1ij_dbar10 b a.1 (u := p1CMap10 D.CC.L (D.κC s j) stdCutoff a.1
          (ntocEta D.CC (p1ijX hR w a).2)) (fun x => ?_) (fun x => ?_) z
        · change p1Mob (D.κC s j) (p1cgGl10 _ _ _ _) = _
          rw [D.hL]
          exact (congrArg (p1Mob (D.κC s j)) ((p1ij_gl10_proj D.CC D.hC1 isCutoff_stdCutoff hA ha₁
            _ h₂ _).trans (p1ij_gl10_inl D.CC hσ isCutoff_stdCutoff hR h ha₁ x))).trans (hmob _)
        · change p1Mob (D.κC s j) (p1cgGl10 _ _ _ _) = _
          rw [D.hL]
          exact ((congrArg (p1Mob (D.κC s j)) ((p1ij_gl10_proj D.CC D.hC1 isCutoff_stdCutoff hA
            ha₁ _ h₂ _).trans (p1ij_gl10_inr D.CC hσ isCutoff_stdCutoff hR h ha₁ h₂ x))).trans
              (hmob _)).trans (p1Mob_eval _ _)
      · have h₂' : (p1cuPt y.down).1.1.2 ≠ 0 := h₂
        rw [p1CObj_of_11 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂']
        funext z
        refine p1ij_dbar11 b a.1 _ (u := p1CMap11 D.CC.L (D.κC s j) stdCutoff a.1 a.2
          (ntocEta D.CC (p1ijX hR w a).2)) (fun x => ?_) z
        change p1Mob (D.κC s j) (p1cgGl11 _ _ _ _ _) = _
        rw [D.hL, p1ijX, p1ij_gl11_proj D.CC D.hC1 isCutoff_stdCutoff hA ha₁ _ h₂,
          p1ij_gl11 D.CC hσ isCutoff_stdCutoff hR h ha₁ h₂, hmob]
    exact fun z => congrFun hdb z
  · have hev : ∀ i, p1cptV (p1cmObjEv (p1soObj D (.C s j) y)) i =
        p1Mob b (nodeU_chart.symm (p1cecTgt (nodeDef212_cc a.1) (nodeDef212_cc a.2)
          (p1cdTau s i))) := fun i => by
      have e := congrFun (congrArg ULift.down (p1CornerUnif_ev D.CC D.hC1 D.hL isCutoff_stdCutoff
        (D.hRC s j) (D.hDC s j) (p1cdTau s) y)) i
      have e' : p1cptV (p1cmObjEv (p1soObj D (.C s j) y)) i =
          p1cEv D.CC (D.κC s j) (p1cdTau s) (p1ijX hR w a) i := by
        refine Eq.trans ?_ e
        fin_cases i <;> rfl
      rw [e', p1cEv_apply, ← hmob]
      exact congrArg (p1Mob (D.κC s j)) (p1ij_val D.CC hσ isCutoff_stdCutoff hR h (p1cdTau s i))
    rw [p1cptCP, hev, hev, hev, p1cdTau_self, p1cdTau, Equiv.swap_apply_self,
      Equiv.swap_apply_self]
    rfl

end Charts

/-! ## 3. The normal forms -/

section NF

variable (F : P1FinFam)

/-- The stabilization points of the corner chart of a family `F : P1FinFam`. -/
lemma p1so_sig : P1gcSig F.D.CC := p1inv_sig F.D F.sig

/-- **One ghost sphere with two marked points, the values far apart**: for every family
`F : P1FinFam`. -/
theorem p1so_N_far {α : StableMap omS2 3 3 F.D.d} {s : Fin 3} {c : p1Conf3}
    (h : P1ClsNNF α s c) (hd : 4 * F.D.εN ≤ dist (p1Pt c 0) (p1Pt c 2)) : P1soMem F.D α := by
  obtain ⟨j, hw, hz, e1, e2⟩ := F.far _ _ hd s
  obtain ⟨y, ha, hη⟩ := p1inu_pt_of F.NF s j hw hz
  refine ⟨.N s j, y, p1cls_iso_N h (p1so_N_obj F.D F.NF s j hw y ha hη) ?_ ?_⟩
  · have := p1intQ_pt (F.D.cN s j) (p1intP (p1intHit (F.D.cN s j) (p1Pt c 0, p1Pt c 2))) 0
    exact e1.symm.trans this.symm
  · have := p1intQ_pt (F.D.cN s j) (p1intP (p1intHit (F.D.cN s j) (p1Pt c 0, p1Pt c 2))) 2
    exact e2.symm.trans this.symm

/-- **One ghost sphere with two marked points, the values near each other**: for a family whose
corner charts reach the pairs of values near the diagonal. -/
theorem p1so_N_near (hW : P1IjNear F.D) {α : StableMap omS2 3 3 F.D.d} {s : Fin 3} {c : p1Conf3}
    (h : P1ClsNNF α s c) (hd : dist (p1Pt c 0) (p1Pt c 2) < 4 * F.D.εN) : P1soMem F.D α := by
  have hσ := p1so_sig F
  obtain ⟨m, hm⟩ := p1ij_NP_CP s
  obtain ⟨j, hj⟩ := hW m _ _ hd
  have hne : p1Pt c 0 ≠ p1Pt c 2 := c.2.2.1
  obtain ⟨hg, hD, m₁, hR, h1, h2, h3⟩ := hj hne
  set P : S2 × S2 × S2 := (p1Pt c 0, p1Pt c 2, p1Pt c 2) with hP
  obtain ⟨hA0, hv⟩ := p1ij_F_val (F.D.κC m j) hg hD
  have hX := p1ijX_mem hR h2 h3
  obtain ⟨hhol, hev⟩ := p1so_C_pt F.D hσ hR m j h1 hA0 hX
  set y := p1ijCPt hR m j hX with hy
  have hevα : p1cmObjEv (p1soObj F.D (.C m j) y) = p1cmObjEv α := by
    apply p1cm_CP_injective m
    rw [hev]
    refine hv.trans ((hm _ _).symm.trans (congrArg _ ?_))
    apply p1cm_NP_injective s
    rw [p1ins_NP_inv]
    obtain ⟨v0, v1⟩ := p1cls_NNF_val h
    rw [p1cptNP, v0, v1 0, v1 1]
    rfl
  have hnf : P1ClsNF α := Or.inr ⟨s, c, h⟩
  have hN := p1mob4RadC_spec F.D.CC (F.D.κC m j) (F.D.hRC m j) isCutoff_stdCutoff (p1cuPt y.down) m
      ((p1co_lt _).trans_le (F.rad4.2.2 m j)) hhol
  refine ⟨.C m j, y, p1cls_iso_of_nf hnf (hN.resolve_right fun hdn => ?_) hevα.symm⟩
  have := p1cls_DNF_diag hdn
  exact p1cls_nf_not_diag hnf (hevα ▸ this)

/-- **One ghost sphere with two marked points**. -/
theorem p1so_N (hW : P1IjNear F.D) {α : StableMap omS2 3 3 F.D.d} {s : Fin 3} {c : p1Conf3}
    (h : P1ClsNNF α s c) : P1soMem F.D α := by
  rcases le_or_gt (4 * F.D.εN) (dist (p1Pt c 0) (p1Pt c 2)) with hd | hd
  exacts [p1so_N_far F h hd, p1so_N_near F hW h hd]

/-- Every node value `q` and every `a₂` with `|a₂| < p1invRa` are reached by a corner chart. -/
theorem p1so_C_of (s : Fin 3) (q : S2) {a₂ : ℂ} (ha : ‖a₂‖ < p1invRa F.D.CC) :
    ∃ (j : Fin F.nC) (y : (p1g2Psi F.D (.C s j)).O) (b : p1Conf3), p1Pt b 2 = q ∧
      P1ClsC0NF (p1soObj F.D (.C s j) y) s a₂ b := by
  obtain ⟨j, hw, hz, e2⟩ := F.ccov s q
  refine ⟨j, _, _, ?_, p1so_C_obj F.D (p1so_sig F) s j ha hw hz⟩
  rw [p1intQ_pt, p1inuPT_pt2]; exact e2

/-- **One ghost sphere with three marked points**: for every family `F : P1FinFam`, every
cross-ratio and every node value. -/
theorem p1so_T {α : StableMap omS2 3 3 F.D.d} {l κ : ℂ} {hl : P1TripLam l κ} {c : p1Conf3}
    (h : P1ClsTNF α l κ hl c) : P1soMem F.D α := by
  by_cases hκ : κ ∈ p1invK F.D.CC
  · obtain ⟨j, hj, hw, hz, e2⟩ := F.tcovV (p1Pt c 2) κ hκ
    refine ⟨.T j, _, p1cls_iso_T h (p1so_T_obj F.D j hj hw hz) ?_⟩
    rw [p1intQ_pt, p1inuPT_pt2]; exact e2.symm
  · obtain ⟨m, a₂, h0, ha, hk⟩ := p1inv_kap_reach (p1invRa_pos F.D.CC) hl.1 hl.2.1 hκ
    subst hk
    obtain ⟨j, y, b, hb, hn⟩ := p1so_C_of F m (p1Pt c 2) ha
    rcases hn with ⟨h', -⟩ | ⟨h0', ha', hn⟩
    · exact absurd h' h0
    · exact ⟨.C m j, y, p1cls_iso_T h (p1cls_C01_T hl hn) hb.symm⟩

/-- **The chain of two ghost spheres**: for every family `F : P1FinFam`. -/
theorem p1so_CNF {α : StableMap omS2 3 3 F.D.d} {m : Fin 3} {c : p1Conf3}
    (h : P1ClsCNF α m c) : P1soMem F.D α := by
  obtain ⟨j, y, b, hb, hn⟩ := p1so_C_of F m (p1Pt c 2) (a₂ := 0)
    (by rw [norm_zero]; exact p1invRa_pos _)
  rcases hn with ⟨-, hn⟩ | ⟨h0, -⟩
  · exact ⟨.C m j, y, p1cls_iso_C h hn hb.symm⟩
  · exact absurd rfl h0

/-- **The normal forms over the small diagonal lie in `Z`**, for every family `F : P1FinFam`. -/
theorem p1so_DNF {α : StableMap omS2 3 3 F.D.d} (h : P1ClsDNF α) : P1soMem F.D α := by
  rcases h with ⟨l, κ, hl, c, h⟩ | ⟨m, c, h⟩
  exacts [p1so_T F h, p1so_CNF F h]

/-- **Every stable map in a normal form is isomorphic to an object of `Z`**, for a family
`F : P1FinFam` whose corner charts reach the pairs of values near the diagonal. -/
theorem p1so_nf_mem (hW : P1IjNear F.D) {α : StableMap omS2 3 3 F.D.d}
    (h : P1ClsNF α ∨ P1ClsDNF α) : ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) := by
  rw [← p1so_mem_iff]
  rcases h with (⟨p, h⟩ | ⟨s, c, h⟩) | h
  exacts [p1so_sm F.D h, p1so_N F hW h, p1so_DNF F h]

end NF

/-- **Every stable map in a normal form is isomorphic to an object of `Z`, for all families with
small sizes.** -/
theorem p1so_small_nf_mem : P1faSmall fun F => ∀ α : StableMap omS2 3 3 F.D.d,
    P1ClsNF α ∨ P1ClsDNF α → ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) :=
  p1fa_small_near.mono fun F hW _ h => p1so_nf_mem F hW h

end GWMemoir
