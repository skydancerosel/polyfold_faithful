import GWMemoir.P1Zf8
import GWMemoir.P1NCa21
import GWMemoir.P1NN117
import GWMemoir.P1TTa11
import GWMemoir.P1CCa23
import GWMemoir.P1Prop31

/-!
# The charts of two families of small size are comparable

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72), for
two families `P1GData2` of charts at stable maps of genus `0` with three marked points and class
`[ℙ¹]`, which are built on the same tree charts `p1mob8CT`, `p1mob8CC`, `p1mob8CN` and have small
radii.  The centres, the atlas and the weights of the smooth chart, and the numbers `εN`, `εT` of
the two families are independent of each other.

* `P1zfPack`: a family on the chosen tree charts; `P1zfPack.E`: the same family with the chosen tree
  charts put in (`P1zfPack.E_eq : X.E = X.D`), so that all families have the same weight `d`;
* `P1zfRho`, `P1zfOK`: radius functions and the conditions on the radii;
* `p1zfAuxTC X Y`, `p1zfAuxNC X Y`: the families with the charts at `D₁₂₃` and at the corners of
  both, and with the ghost-bubble charts of `X` and the corner charts of `Y`;
* **`p1zf_cross`**: every chart of `X` and every chart of `Y` are locally comparable (`P1zfLoc`):
  near every pair of points with isomorphic objects the objects correspond under an
  sc-diffeomorphism between open sets.

At glued points and at the points of the smooth charts the comparison goes through the models at
smooth centres (`GWMemoir.P1Zf7`); at nodal points it is the transition of the auxiliary families.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Families on the chosen tree charts -/

/-- **A family of charts on the chosen tree charts.** -/
structure P1zfPack where
  nN : ℕ
  nT : ℕ
  nC : ℕ
  D : P1GData2 nN nT nC
  hCT : D.CT = p1mob8CT
  hCC : D.CC₀ = p1mob8CC
  hA : D.A = ntA2 p1mob8CN

namespace P1zfPack

variable (X : P1zfPack)

/-- Reads a field of `X.D` with the chosen tree charts put in. -/
local macro "p1zf_field" X:ident : tactic => `(tactic| (
  obtain ⟨nN, nT, nC, D, hCT, hCC, hA⟩ := $X
  cases D
  dsimp only at hCT hCC hA ⊢
  subst hCT hCC hA
  assumption))

/-- **The family with the chosen tree charts put in.** -/
def E : P1GData2 X.nN X.nT X.nC where
  As := X.D.As
  hAs := X.D.hAs
  hcov := X.D.hcov
  GS := X.D.GS
  δs := X.D.δs
  h0s := X.D.h0s
  hmonos := X.D.hmonos
  hδs := X.D.hδs
  CT := p1mob8CT
  hle := by p1zf_field X
  hE := by p1zf_field X
  hEc := by p1zf_field X
  hT1 := by p1zf_field X
  A := ntA2 p1mob8CN
  hA := by p1zf_field X
  hDN := by p1zf_field X
  hG := by p1zf_field X
  hσ := by p1zf_field X
  h1 := by p1zf_field X
  cN := X.D.cN
  rN := X.D.rN
  hRN := by p1zf_field X
  hSN := by p1zf_field X
  lT := X.D.lT
  ΛT := X.D.ΛT
  hΛT := X.D.hΛT
  κT := X.D.κT
  cT := X.D.cT
  rT := X.D.rT
  ρT := X.D.ρT
  hRT := by p1zf_field X
  hST := by p1zf_field X
  hΛo := X.D.hΛo
  hκT := X.D.hκT
  hρT := X.D.hρT
  CC₀ := p1mob8CC
  hC1 := by p1zf_field X
  hL := by p1zf_field X
  κC := X.D.κC
  rC := X.D.rC
  hRC := by p1zf_field X
  hDC := by p1zf_field X
  εN := X.D.εN
  εT := X.D.εT
  hEN := by p1zf_field X
  hET := by p1zf_field X
  hdNN := X.D.hdNN
  hdNT := X.D.hdNT

/-- **It is the same family.** -/
theorem E_eq : X.E = X.D := by
  obtain ⟨nN, nT, nC, D, hCT, hCC, hA⟩ := X
  cases D
  dsimp only at hCT hCC hA ⊢
  subst hCT hCC hA
  rfl

/-- The common weight of the stable maps. -/
abbrev _root_.GWMemoir.p1zfd : ℝ := p1mob8CT.δ 0

end P1zfPack

/-! ## 2. The conditions on the radii -/

/-- **Radius functions** for the transitions at the nodal points. -/
structure P1zfRho where
  N₁ : p1Conf3 → ℝ
  T₁ : p1Conf3 → ℝ
  T₂ : p1Conf3 → ℝ
  C₂ : p1Conf3 → ℝ
  N₃ : p1Conf3 → ℝ
  C₃ : p1Conf3 → ℝ
  C₄ : p1Conf3 → ℝ

/-- **The conditions on the radii of a family**: the functions `ρ` are radius functions for the
lifts of the transitions at the nodal points, and the radii lie below them at the centres. -/
structure P1zfOK (ρ : P1zfRho) {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop where
  nn : P1ng1RadD D ρ.N₁
  tt : P1ttRadD D ρ.T₁
  tc : P1tc1RadD D ρ.T₂ ρ.C₂
  nc : P1nc1RadD D ρ.N₃ ρ.C₃
  cc : P1ccRadD D ρ.C₄
  rN₁ : ∀ s j, D.rN s j ≤ ρ.N₁ (D.cN s j)
  rN₃ : ∀ s j, D.rN s j ≤ ρ.N₃ (D.cN s j)
  rT₁ : ∀ j, D.rT j ≤ ρ.T₁ (D.cT j)
  rT₂ : ∀ j, D.rT j ≤ ρ.T₂ (D.cT j)
  rC₂ : ∀ s j, D.rC s j ≤ ρ.C₂ (D.κC s j)
  rC₃ : ∀ s j, D.rC s j ≤ ρ.C₃ (D.κC s j)
  rC₄ : ∀ s j, D.rC s j ≤ ρ.C₄ (D.κC s j)

/-- **Every point without nodes has a local chart into the model at a smooth centre.** -/
def P1zfCharts {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop :=
  ∀ i q, P1p12Gl D i q → ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D i) q

/-! ## 3. The nodal points of one family -/

section Nodal

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {ρ : P1zfRho}

/-- A nodal point is not isomorphic to an object of the smooth chart. -/
lemma p1zf_notMem_V {i : P1GIdx nN nT nC} {q : (p1g2Psi D i).O} (hq : ¬ P1p12Gl D i q) :
    q ∉ p1g2V D i := fun ⟨_, ⟨f⟩⟩ => (p1pq_isEmpty_nodal D hq rfl).false f

/-- **The comparison at the nodal points of two charts of one family.** -/
def P1zfNodal (D : P1GData2 nN nT nC) (i i' : P1GIdx nN nT nC) : Prop :=
  ∀ q q', ¬ P1p12Gl D i q → Nonempty (StableMap.Iso (p1zfo D i q) (p1zfo D i' q')) →
    P1zfLocAt (p1g2Psi D i).P (p1zfo D i) (p1g2Psi D i').P (p1zfo D i') q q'

lemma p1zf_nodal_of {i i' : P1GIdx nN nT nC}
    (H : ∀ q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i'), q ∉ p1g2V D i → ¬ P1p12Gl D i q →
      P1g2LocAt D i i' q) : P1zfNodal D i i' := fun q q' hq hi =>
  p1zf_locAt_of_P1g2LocAt (H q ⟨q', hi⟩ (p1zf_notMem_V hq) hq) hi

theorem p1zf_nodal_NC (H : P1zfOK ρ D) (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC) :
    P1zfNodal D (.N s j) (.C s' j') :=
  p1zf_nodal_of fun q hq hV hg => p1nc1_NCZero H.nc H.rN₃ H.rC₃ s j s' j' q hq hV (not_not.1 hg)

theorem p1zf_nodal_TT (H : P1zfOK ρ D) (j j' : Fin nT) : P1zfNodal D (.T j) (.T j') :=
  p1zf_nodal_of fun q hq _ hg => p1tt_TTZero D H.tt H.rT₁ j j' q hq (not_not.1 hg)

theorem p1zf_nodal_TC (H : P1zfOK ρ D) (j : Fin nT) (s : Fin 3) (j' : Fin nC) :
    P1zfNodal D (.T j) (.C s j') :=
  p1zf_nodal_of fun q hq _ hg => p1tc1_TCZero H.tc H.rT₂ H.rC₂ j s j' q hq (not_not.1 hg)

theorem p1zf_nodal_CC (H : P1zfOK ρ D) (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) :
    P1zfNodal D (.C s j) (.C s' j') :=
  p1zf_nodal_of (p1cc_CCZero (p1cc_two H.cc H.rC₄ s j s' j')
    (p1tc1_ccOne (p1tc1_CC01 H.tc H.rC₂ s j s' j') (p1nc1_CC10 H.nc H.rC₃ s j s' j')))

end Nodal

/-! ## 4. The auxiliary families -/

section Aux

variable (X Y : P1zfPack)

/-- **Two charts at `D₁₂₃`, one of each family.** -/
def p1zfAuxTT (j : Fin X.nT) (j' : Fin Y.nT) : P1GData2 0 2 0 :=
  { X.E with
    cN := fun _ => Fin.elim0
    rN := fun _ => Fin.elim0
    hRN := fun _ => Fin.rec0
    hSN := fun _ => Fin.rec0
    hEN := fun _ => Fin.rec0
    hdNN := fun _ => Fin.rec0
    hdNT := fun _ => Fin.rec0
    εT := max X.E.εT Y.E.εT
    lT := ![X.E.lT j, Y.E.lT j']
    ΛT := ![X.E.ΛT j, Y.E.ΛT j']
    hΛT := Fin.forall_fin_two.2 ⟨X.E.hΛT j, Y.E.hΛT j'⟩
    κT := ![X.E.κT j, Y.E.κT j']
    cT := ![X.E.cT j, Y.E.cT j']
    rT := ![X.E.rT j, Y.E.rT j']
    ρT := ![X.E.ρT j, Y.E.ρT j']
    hRT := Fin.forall_fin_two.2 ⟨X.E.hRT j, Y.E.hRT j'⟩
    hST := Fin.forall_fin_two.2 ⟨X.E.hST j, Y.E.hST j'⟩
    hΛo := Fin.forall_fin_two.2 ⟨X.E.hΛo j, Y.E.hΛo j'⟩
    hκT := Fin.forall_fin_two.2 ⟨X.E.hκT j, Y.E.hκT j'⟩
    hρT := Fin.forall_fin_two.2 ⟨X.E.hρT j, Y.E.hρT j'⟩
    hET := Fin.forall_fin_two.2
      ⟨fun x hx y hy h => (X.E.hET j x hx y hy h).trans_le (le_max_left _ _),
        fun x hx y hy h => (Y.E.hET j' x hx y hy h).trans_le (le_max_right _ _)⟩
    κC := fun _ => Fin.elim0
    rC := fun _ => Fin.elim0
    hRC := fun _ => Fin.rec0
    hDC := fun _ => Fin.rec0 }

/-- **The charts at `D₁₂₃` of the first family and the corner charts of the second.** -/
def p1zfAuxTC : P1GData2 0 X.nT Y.nC :=
  { X.E with
    cN := fun _ => Fin.elim0
    rN := fun _ => Fin.elim0
    hRN := fun _ => Fin.rec0
    hSN := fun _ => Fin.rec0
    hEN := fun _ => Fin.rec0
    hdNN := fun _ => Fin.rec0
    hdNT := fun _ => Fin.rec0
    κC := Y.E.κC
    rC := Y.E.rC
    hRC := Y.E.hRC
    hDC := Y.E.hDC }

/-- **The ghost-bubble charts of the first family and the corner charts of the second.** -/
def p1zfAuxNC : P1GData2 X.nN 0 Y.nC :=
  { X.E with
    lT := Fin.elim0
    ΛT := Fin.elim0
    hΛT := Fin.rec0
    κT := Fin.elim0
    cT := Fin.elim0
    rT := Fin.elim0
    ρT := Fin.elim0
    hRT := Fin.rec0
    hST := Fin.rec0
    hΛo := Fin.rec0
    hκT := Fin.rec0
    hρT := Fin.rec0
    hET := Fin.rec0
    εT := X.E.εN
    hdNT := X.E.hdNN
    κC := Y.E.κC
    rC := Y.E.rC
    hRC := Y.E.hRC
    hDC := Y.E.hDC }

/-- **Two corner charts at each corner, one of each family.** -/
def p1zfAuxCC (j : Fin X.nC) (j' : Fin Y.nC) : P1GData2 0 0 2 :=
  { X.E with
    cN := fun _ => Fin.elim0
    rN := fun _ => Fin.elim0
    hRN := fun _ => Fin.rec0
    hSN := fun _ => Fin.rec0
    hEN := fun _ => Fin.rec0
    hdNN := fun _ => Fin.rec0
    hdNT := fun _ => Fin.rec0
    lT := Fin.elim0
    ΛT := Fin.elim0
    hΛT := Fin.rec0
    κT := Fin.elim0
    cT := Fin.elim0
    rT := Fin.elim0
    ρT := Fin.elim0
    hRT := Fin.rec0
    hST := Fin.rec0
    hΛo := Fin.rec0
    hκT := Fin.rec0
    hρT := Fin.rec0
    hET := Fin.rec0
    κC := fun s => ![X.E.κC s j, Y.E.κC s j']
    rC := fun s => ![X.E.rC s j, Y.E.rC s j']
    hRC := fun s => Fin.forall_fin_two.2 ⟨X.E.hRC s j, Y.E.hRC s j'⟩
    hDC := fun s => Fin.forall_fin_two.2 ⟨X.E.hDC s j, Y.E.hDC s j'⟩ }

variable {X Y} {ρ : P1zfRho}

lemma P1zfOK.auxTT (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (j : Fin X.nT) (j' : Fin Y.nT) :
    P1zfOK ρ (p1zfAuxTT X Y j j') where
  nn := hX.nn
  tt := hX.tt
  tc := ⟨hX.tc.sig, hX.tc.wt_lt, hX.tc.wt, hX.tc.radT, hX.tc.radC⟩
  nc := ⟨hX.nc.sig, hX.nc.wt_lt, hX.nc.wt, hX.nc.radN, hX.nc.radC⟩
  cc := hX.cc
  rN₁ := fun _ => Fin.rec0
  rN₃ := fun _ => Fin.rec0
  rT₁ := Fin.forall_fin_two.2 ⟨hX.rT₁ j, hY.rT₁ j'⟩
  rT₂ := Fin.forall_fin_two.2 ⟨hX.rT₂ j, hY.rT₂ j'⟩
  rC₂ := fun _ => Fin.rec0
  rC₃ := fun _ => Fin.rec0
  rC₄ := fun _ => Fin.rec0

lemma P1zfOK.auxTC (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) : P1zfOK ρ (p1zfAuxTC X Y) where
  nn := hX.nn
  tt := hX.tt
  tc := ⟨hX.tc.sig, hX.tc.wt_lt, hX.tc.wt, hX.tc.radT, hX.tc.radC⟩
  nc := ⟨hX.nc.sig, hX.nc.wt_lt, hX.nc.wt, hX.nc.radN, hX.nc.radC⟩
  cc := hX.cc
  rN₁ := fun _ => Fin.rec0
  rN₃ := fun _ => Fin.rec0
  rT₁ := hX.rT₁
  rT₂ := hX.rT₂
  rC₂ := hY.rC₂
  rC₃ := hY.rC₃
  rC₄ := hY.rC₄

lemma P1zfOK.auxNC (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) : P1zfOK ρ (p1zfAuxNC X Y) where
  nn := hX.nn
  tt := hX.tt
  tc := ⟨hX.tc.sig, hX.tc.wt_lt, hX.tc.wt, hX.tc.radT, hX.tc.radC⟩
  nc := ⟨hX.nc.sig, hX.nc.wt_lt, hX.nc.wt, hX.nc.radN, hX.nc.radC⟩
  cc := hX.cc
  rN₁ := hX.rN₁
  rN₃ := hX.rN₃
  rT₁ := Fin.rec0
  rT₂ := Fin.rec0
  rC₂ := hY.rC₂
  rC₃ := hY.rC₃
  rC₄ := hY.rC₄

lemma P1zfOK.auxCC (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (j : Fin X.nC) (j' : Fin Y.nC) :
    P1zfOK ρ (p1zfAuxCC X Y j j') where
  nn := hX.nn
  tt := hX.tt
  tc := ⟨hX.tc.sig, hX.tc.wt_lt, hX.tc.wt, hX.tc.radT, hX.tc.radC⟩
  nc := ⟨hX.nc.sig, hX.nc.wt_lt, hX.nc.wt, hX.nc.radN, hX.nc.radC⟩
  cc := hX.cc
  rN₁ := fun _ => Fin.rec0
  rN₃ := fun _ => Fin.rec0
  rT₁ := Fin.rec0
  rT₂ := Fin.rec0
  rC₂ := fun s => Fin.forall_fin_two.2 ⟨hX.rC₂ s j, hY.rC₂ s j'⟩
  rC₃ := fun s => Fin.forall_fin_two.2 ⟨hX.rC₃ s j, hY.rC₃ s j'⟩
  rC₄ := fun s => Fin.forall_fin_two.2 ⟨hX.rC₄ s j, hY.rC₄ s j'⟩

/-! ## 5. The pairs of nodal points of two families -/

variable (X Y) in
/-- **The comparison at the nodal points of two charts of two families.** -/
def P1zfNodal2 (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC) : Prop :=
  ∀ (q : (p1g2Psi X.E i).O) (q' : (p1g2Psi Y.E i').O), ¬ P1p12Gl X.E i q →
    ¬ P1p12Gl Y.E i' q' → Nonempty (StableMap.Iso (p1zfo X.E i q) (p1zfo Y.E i' q')) →
    P1zfLocAt (p1g2Psi X.E i).P (p1zfo X.E i) (p1g2Psi Y.E i').P (p1zfo Y.E i') q q'

lemma P1zfNodal2.symm {i : P1GIdx X.nN X.nT X.nC} {i' : P1GIdx Y.nN Y.nT Y.nC}
    (h : P1zfNodal2 X Y i i') : P1zfNodal2 Y X i' i := fun q q' hq hq' ⟨f⟩ =>
  (h q' q hq' hq ⟨f.symm⟩).symm

theorem p1zf_n2_TT (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (j : Fin X.nT) (j' : Fin Y.nT) :
    P1zfNodal2 X Y (.T j) (.T j') := fun q q' hq _ hi =>
  p1zf_nodal_TT (hX.auxTT hY j j') 0 1 q q' hq hi

theorem p1zf_n2_TC (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (j : Fin X.nT) (s : Fin 3)
    (j' : Fin Y.nC) : P1zfNodal2 X Y (.T j) (.C s j') := fun q q' hq _ hi =>
  p1zf_nodal_TC (hX.auxTC hY) j s j' q q' hq hi

theorem p1zf_n2_NC (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (s : Fin 3) (j : Fin X.nN)
    (s' : Fin 3) (j' : Fin Y.nC) : P1zfNodal2 X Y (.N s j) (.C s' j') := fun q q' hq _ hi =>
  p1zf_nodal_NC (hX.auxNC hY) s j s' j' q q' hq hi

theorem p1zf_n2_CC (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (s : Fin 3) (j : Fin X.nC)
    (s' : Fin 3) (j' : Fin Y.nC) : P1zfNodal2 X Y (.C s j) (.C s' j') := fun q q' hq _ hi =>
  p1zf_nodal_CC (hX.auxCC hY j j') s 0 s' 1 q q' hq hi

end Aux

end GWMemoir
