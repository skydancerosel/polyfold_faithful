import GWMemoir.P1Zb4

/-!
# Auxiliary families with charts of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Theorem 3.22 (p. 79), for families of charts on the chosen tree charts (`GWMemoir.P1zbFam`).

* `P1zbCh0`: a chart of a space of stable maps; `p1zbC D i`: the chart `i` of the family `D`;
* `P1zbIn X`: the transition data of the family `X` exist, with Theorem 3.22;
  **`p1zb_in_of`**: this holds if every chart of `X` is a chart of a family with the conditions
  `GWMemoir.P1zfAdm`;
* `P1zbFam.auxS`: the nodal charts of `Y` with the smooth chart of `X`; `auxTT`, `auxTC`, `auxNC`,
  `auxCC`, `auxNN`: families with nodal charts of both `X` and `Y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Charts -/

/-- **A chart**: an M-polyfold with a stable map at every point. -/
structure P1zbCh0 (d : ℝ) where
  O : Type 1
  [topO : TopologicalSpace O]
  [t2O : T2Space O]
  [paraO : ParacompactSpace O]
  P : MPolyfold O
  ob : O → StableMap omS2 3 3 d

attribute [instance] P1zbCh0.topO P1zbCh0.t2O P1zbCh0.paraO

/-- The local comparison of two charts. -/
def P1zbCh0.Loc {d : ℝ} (A B : P1zbCh0 d) : Prop := P1zfLoc A.P A.ob B.P B.ob

/-- The closure condition for two charts. -/
def P1zbCh0.Closed {d : ℝ} (A B : P1zbCh0 d) : Prop :=
  ∀ o : A.O, ∃ U : Set A.O, IsOpen U ∧ o ∈ U ∧ P1zfClosed A.ob B.ob ∅ U

/-- The chart `i` of the family `D`. -/
def p1zbC {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (i : P1GIdx nN nT nC) : P1zbCh0 D.d where
  O := (p1g2Psi D i).O
  P := (p1g2Psi D i).P
  ob := p1zfo D i

/-- **The transition data of the family exist**, with memoir Theorem 3.22. -/
def P1zbIn (X : P1zbFam) : Prop :=
  ∃ In : P1G2TransIn X.F, Theorem_3_22 (p1g2UC X.F) (p1g2TD X.F In)

section In

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

lemma p1zb_scLocOff {i i' : P1GIdx nN nT nC} (h : (p1zbC D i).Loc (p1zbC D i'))
    (V : Set (p1g2Psi D i).O) : P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') V := by
  intro q hq _
  have := p1g2_hG D i'
  obtain ⟨W, τ, g, hW, hqW, -, hi, hd⟩ := h q _ (p1nstTau_iso hq)
  have e : EqOn τ (p1nstTau (p1g2Psi D i) (p1g2Psi D i')) W := fun x hx => by
    obtain ⟨f⟩ := hi x hx
    exact p1nstTau_eq_of_iso f
  refine ⟨W, g, hqW, fun x hx => ⟨τ x, hi x hx⟩, ?_⟩
  have h1 := hd.congr_left e
  rw [image_congr e] at h1
  exact h1

/-- **The transition data from the local comparisons and the closure conditions.** -/
theorem p1zb_in_of_loc (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
    (h : ∀ i i', (p1zbC D i).Loc (p1zbC D i')) (hc : ∀ i i', (p1zbC D i).Closed (p1zbC D i')) :
    ∃ In : P1G2TransIn D, Theorem_3_22 (p1g2UC D) (p1g2TD D In) := by
  have In : P1G2TransIn D :=
    { csmInv := p1g2_csmInv D hσ
      offNN := fun _ _ _ _ => p1zb_scLocOff (h _ _) _
      offNC := fun _ _ _ _ => p1zb_scLocOff (h _ _) _
      offTT := fun _ _ _ => p1zb_scLocOff (h _ _) _
      offTC := fun _ _ _ => p1zb_scLocOff (h _ _) _
      offCC := fun _ _ _ _ _ => p1zb_scLocOff (h _ _) _ }
  exact ⟨In, t4g_theorem_3_22_of_closed (p1g2_hG D)
    (fun i j _ => (p1zf_localTrans_iff _ _).2 (h i j)) (fun i j _ o => hc i j o) _⟩

end In

/-- **A chart of a family with the conditions `P1zfAdm ρ`.** -/
def P1zbOf (ρ : P1zfRho) (A : P1zbCh0 p1zfd) : Prop :=
  ∃ X : P1zfPack, P1zfAdm ρ X.E ∧ ∃ i, A = p1zbC X.E i

/-- **The transition data of a family** whose charts are charts of families with the conditions. -/
theorem p1zb_in_of {ρ : P1zfRho} {X : P1zbFam} (h : ∀ i, P1zbOf ρ (p1zbC X.F i)) : P1zbIn X := by
  refine p1zb_in_of_loc X.sig (fun i i' => ?_) fun i i' => ?_
  · obtain ⟨X₁, h₁, i₁, e₁⟩ := h i
    obtain ⟨X₂, h₂, i₂, e₂⟩ := h i'
    rw [e₁, e₂]
    exact p1zf_cross h₁.ok h₂.ok h₁.charts h₂.charts i₁ i₂
  · obtain ⟨X₁, h₁, i₁, e₁⟩ := h i
    obtain ⟨X₂, h₂, i₂, e₂⟩ := h i'
    rw [e₁, e₂]
    exact p1zf_closed h₁ h₂ i₁ i₂

theorem P1zfAdm.in {ρ : P1zfRho} {X : P1zbFam} (h : P1zfAdm ρ X.F) : P1zbIn X :=
  p1zb_in_of (ρ := ρ) fun i => ⟨X.toP1zfPack, h, i, rfl⟩

/-! ## 2. The auxiliary families -/

namespace P1zbFam

variable (X Y : P1zbFam)

/-- **The nodal charts of `Y` with the smooth chart of `X`.** -/
def auxS : P1zbFam where
  toP1zfPack := ⟨Y.nN, Y.nT, Y.nC, { Y.E with
    As := X.E.As, hAs := X.E.hAs, hcov := X.E.hcov, GS := X.E.GS, δs := X.E.δs, h0s := X.E.h0s
    hmonos := X.E.hmonos, hδs := X.E.hδs }, rfl, rfl, rfl⟩
  hN := Y.hN
  hT := Y.hT
  hC := Y.hC
  hΛ := Y.hΛ

/-- **Two charts at `D₁₂₃`, one of each family.** -/
def auxTT (j : Fin X.nT) (j' : Fin Y.nT) : P1zbFam where
  toP1zfPack := ⟨0, 2, 0, p1zfAuxTT X.toP1zfPack Y.toP1zfPack j j', rfl, rfl, rfl⟩
  hN := fun _ => Fin.rec0
  hT := Fin.forall_fin_two.2 ⟨X.hT j, Y.hT j'⟩
  hC := fun _ => Fin.rec0
  hΛ := Fin.forall_fin_two.2 ⟨X.hΛ j, Y.hΛ j'⟩

/-- **The charts at `D₁₂₃` of `X` and the corner charts of `Y`.** -/
def auxTC : P1zbFam where
  toP1zfPack := ⟨0, X.nT, Y.nC, p1zfAuxTC X.toP1zfPack Y.toP1zfPack, rfl, rfl, rfl⟩
  hN := fun _ => Fin.rec0
  hT := X.hT
  hC := Y.hC
  hΛ := X.hΛ

/-- **The ghost-bubble charts of `X` and the corner charts of `Y`.** -/
def auxNC : P1zbFam where
  toP1zfPack := ⟨X.nN, 0, Y.nC, p1zfAuxNC X.toP1zfPack Y.toP1zfPack, rfl, rfl, rfl⟩
  hN := X.hN
  hT := Fin.rec0
  hC := Y.hC
  hΛ := Fin.rec0

/-- **Two corner charts at each corner, one of each family.** -/
def auxCC (j : Fin X.nC) (j' : Fin Y.nC) : P1zbFam where
  toP1zfPack := ⟨0, 0, 2, p1zfAuxCC X.toP1zfPack Y.toP1zfPack j j', rfl, rfl, rfl⟩
  hN := fun _ => Fin.rec0
  hT := Fin.rec0
  hC := fun s => Fin.forall_fin_two.2 ⟨X.hC s j, Y.hC s j'⟩
  hΛ := Fin.rec0

/-- The distance `d(c₀, c₂)`. -/
def _root_.GWMemoir.p1zbDist (c : p1Conf3) : ℝ := dist (p1Pt c 0) (p1Pt c 2)

/-- `P1esNRad` on the chosen charts. -/
def _root_.GWMemoir.P1zbNR (c : p1Conf3) (r ε : ℝ) : Prop :=
  P1esNRad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono p1mob9_hDN c r ε

/-- **One ghost-bubble chart of each family**, at the same main component. -/
def auxNN (s : Fin 3) (j : Fin X.nN) (j' : Fin Y.nN) (ε : ℝ)
    (h : P1zbNR (X.E.cN s j) (X.E.rN s j) ε ∧ P1zbNR (Y.E.cN s j') (Y.E.rN s j') ε)
    (h' : 4 * ε ≤ p1zbDist (X.E.cN s j) ∧ 4 * ε ≤ p1zbDist (Y.E.cN s j')) : P1zbFam where
  toP1zfPack := ⟨2, 0, 0, { X.E with
    cN := fun _ => ![X.E.cN s j, Y.E.cN s j']
    rN := fun _ => ![X.E.rN s j, Y.E.rN s j']
    hRN := fun _ => Fin.forall_fin_two.2 ⟨X.E.hRN s j, Y.E.hRN s j'⟩
    hSN := fun _ => Fin.forall_fin_two.2 ⟨X.E.hSN s j, Y.E.hSN s j'⟩
    εN := ε
    εT := ε
    hEN := fun _ => Fin.forall_fin_two.2 ⟨h.1, h.2⟩
    hdNN := fun _ => Fin.forall_fin_two.2
      ⟨le_trans (by linarith) h'.1, le_trans (by linarith) h'.2⟩
    hdNT := fun _ => Fin.forall_fin_two.2
      ⟨le_trans (by linarith) h'.1, le_trans (by linarith) h'.2⟩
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
    κC := fun _ => Fin.elim0
    rC := fun _ => Fin.elim0
    hRC := fun _ => Fin.rec0
    hDC := fun _ => Fin.rec0 }, rfl, rfl, rfl⟩
  hN := fun _ => Fin.forall_fin_two.2 ⟨X.hN s j, Y.hN s j'⟩
  hT := Fin.rec0
  hC := fun _ => Fin.rec0
  hΛ := Fin.rec0

/-- **One ghost-bubble chart at each main component**, all with the centre of `N_{s,j}`. -/
def auxN (s : Fin 3) (j : Fin X.nN) : P1zbFam where
  toP1zfPack := ⟨1, 0, 0, { X.E with
    cN := fun _ _ => X.E.cN s j
    rN := fun _ _ => X.E.rN s j
    hRN := fun _ _ => X.E.hRN s j
    hSN := fun _ _ => X.E.hSN s j
    εT := X.E.εN
    hEN := fun _ _ => X.E.hEN s j
    hdNN := fun _ _ => X.E.hdNN s j
    hdNT := fun _ _ => X.E.hdNN s j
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
    κC := fun _ => Fin.elim0
    rC := fun _ => Fin.elim0
    hRC := fun _ => Fin.rec0
    hDC := fun _ => Fin.rec0 }, rfl, rfl, rfl⟩
  hN := fun _ _ => X.hN s j
  hT := Fin.rec0
  hC := fun _ => Fin.rec0
  hΛ := Fin.rec0

end P1zbFam

/-! ## 3. Their charts -/

section Charts

variable {X Y : P1zbFam} {ρ : P1zfRho}

/-- The charts of the family `X`. -/
lemma P1zfAdm.of (h : P1zfAdm ρ X.F) (i) : P1zbOf ρ (p1zbC X.F i) :=
  ⟨X.toP1zfPack, h, i, rfl⟩

theorem p1zb_in_auxS (hX : P1zfAdm ρ X.F) (hY : P1zfAdm ρ Y.F) : P1zbIn (X.auxS Y) := by
  refine p1zb_in_of (ρ := ρ) ?_
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩)
  · exact ⟨X.toP1zfPack, hX, .sm, by p1ord_kernel_rfl⟩
  · exact ⟨Y.toP1zfPack, hY, .N s j, by p1ord_kernel_rfl⟩
  · exact ⟨Y.toP1zfPack, hY, .T j, by p1ord_kernel_rfl⟩
  · exact ⟨Y.toP1zfPack, hY, .C s j, by p1ord_kernel_rfl⟩

theorem p1zb_in_auxTT (hX : P1zfAdm ρ X.F) (hY : P1zfAdm ρ Y.F) (j j') :
    P1zbIn (X.auxTT Y j j') := by
  refine p1zb_in_of (ρ := ρ) ?_
  rintro (_ | ⟨s, i⟩ | i | ⟨s, i⟩)
  · exact ⟨X.toP1zfPack, hX, .sm, by p1ord_kernel_rfl⟩
  · exact i.elim0
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ⟨X.toP1zfPack, hX, .T j, by p1ord_kernel_rfl⟩
    · exact ⟨Y.toP1zfPack, hY, .T j', by p1ord_kernel_rfl⟩
  · exact i.elim0

theorem p1zb_in_auxTC (hX : P1zfAdm ρ X.F) (hY : P1zfAdm ρ Y.F) : P1zbIn (X.auxTC Y) := by
  refine p1zb_in_of (ρ := ρ) ?_
  rintro (_ | ⟨s, i⟩ | i | ⟨s, i⟩)
  · exact ⟨X.toP1zfPack, hX, .sm, by p1ord_kernel_rfl⟩
  · exact i.elim0
  · exact ⟨X.toP1zfPack, hX, .T i, by p1ord_kernel_rfl⟩
  · exact ⟨Y.toP1zfPack, hY, .C s i, by p1ord_kernel_rfl⟩

theorem p1zb_in_auxNC (hX : P1zfAdm ρ X.F) (hY : P1zfAdm ρ Y.F) : P1zbIn (X.auxNC Y) := by
  refine p1zb_in_of (ρ := ρ) ?_
  rintro (_ | ⟨s, i⟩ | i | ⟨s, i⟩)
  · exact ⟨X.toP1zfPack, hX, .sm, by p1ord_kernel_rfl⟩
  · exact ⟨X.toP1zfPack, hX, .N s i, by p1ord_kernel_rfl⟩
  · exact i.elim0
  · exact ⟨Y.toP1zfPack, hY, .C s i, by p1ord_kernel_rfl⟩

theorem p1zb_in_auxCC (hX : P1zfAdm ρ X.F) (hY : P1zfAdm ρ Y.F) (j j') :
    P1zbIn (X.auxCC Y j j') := by
  refine p1zb_in_of (ρ := ρ) ?_
  rintro (_ | ⟨s, i⟩ | i | ⟨s, i⟩)
  · exact ⟨X.toP1zfPack, hX, .sm, by p1ord_kernel_rfl⟩
  · exact i.elim0
  · exact i.elim0
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ⟨X.toP1zfPack, hX, .C s j, by p1ord_kernel_rfl⟩
    · exact ⟨Y.toP1zfPack, hY, .C s j', by p1ord_kernel_rfl⟩

theorem p1zb_in_auxNN {s j j' ε h h'} (hX : P1zfAdm ρ (X.auxN s j).F)
    (hY : P1zfAdm ρ (Y.auxN s j').F) : P1zbIn (X.auxNN Y s j j' ε h h') := by
  refine p1zb_in_of (ρ := ρ) ?_
  rintro (_ | ⟨t, i⟩ | i | ⟨t, i⟩)
  · exact ⟨(X.auxN s j).toP1zfPack, hX, .sm, by p1ord_kernel_rfl⟩
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ⟨(X.auxN s j).toP1zfPack, hX, .N t (0 : Fin 1), by p1ord_kernel_rfl⟩
    · exact ⟨(Y.auxN s j').toP1zfPack, hY, .N t (0 : Fin 1), by p1ord_kernel_rfl⟩
  · exact i.elim0
  · exact i.elim0

end Charts

end GWMemoir
