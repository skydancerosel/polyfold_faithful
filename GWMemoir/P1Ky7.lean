import GWMemoir.P1Ky6
import GWMemoir.P1Kd4
import GWMemoir.P1Kj20

/-!
# The four types of the glued surface of a chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

For the gluing parameters `a = (a₁, a₂)` the glued surface is the chain (`a = 0`), a surface with
two components (one parameter vanishes), or a sphere.  This file describes the four cases by one
set of data and reads maps and forms on the glued surface on the three spheres `A`, `B`, `C`.

* `P1kyNf`: the glued surface, the twist, the three maps of `A`, `B`, `C`, the glued maps in the chart
  at `e₂` and in the charts `ψ₁`, `ψ₂`, the glued forms; `P1kyNa`: the four cases;
* `P1kyNf.cp`, `P1kyNf.tf`: forms on the glued surface and compatible triples of forms correspond;
* `P1kyMp`: maps and forms read on the parts of the three spheres which are used;
* `P1kyHc`: the memoir's hat gluing, read on the three spheres;
* `p1ky_y0_mem`: a smooth centre is a smooth point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The point `y₀` of a smooth map `U_{y₀}` is a smooth point.** -/
theorem p1ky_y0_mem {C : NTChart chain3 ntCentre3} {x : (ntEuSc C) 0}
    (hx : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp (p1ccUx x) i)) : x ∈ (ntEuSc C).smooth := by
  have hx' : ContMDiff 𝐈 𝐈 ∞ (p1ccUx x) := fun z => by
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    exact (NTSph.contMDiffAt_comp_iff chain3.k i _ y).2 (hx i y)
  have hs : P1kjSm ntCentre3.fold (p1hiSec ntCentre3.fold (p1ccUx x)) :=
    p1kj_sec_smooth ntCentre3.contMDiff_fold hx' fun y => p1NLocEx_mem_img _ _
  have he : p1hiSec ntCentre3.fold (p1ccUx x) = ntocEta C x := funext fun y => p1NLocInv_ex _ _
  rw [he] at hs
  obtain ⟨v, hv, hl⟩ := p1kj_smooth_rep (p1hi_at_tree C) (p1hi_cap_tree C) ntCentre3.contMDiff_fold
    hs C.h0 C.hmono C.hδ
  have hr := (ntocEta_spec C x).2.2.1
  have e : v = x.1 := Prod.ext
    (funext fun ik => H_ext_ae ((hv.1 ik.1 ik.2).trans (hr.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((hv.2 jk.1 jk.2).1.trans (hr.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((hv.2 jk.1 jk.2).2).trans ((hr.2 jk.1 jk.2).2).symm)))
  exact p1kjc_mem_smooth fun n => (hl n).imp fun w hw => hw.trans e

/-! ## 1. The data -/

/-- The derivative of the rotation `r`. -/
def p1kyDr (w : S2) : E2 →L[ℝ] E2 := mfderiv 𝐈 𝐈 gwIso_R w

/-- The derivative of the involution `I_a` of the neck. -/
def p1kyDI (a : ℂ) (w : S2) : E2 →L[ℝ] E2 := mfderiv 𝐈 𝐈 (t4kI a) w

/-- **A glued surface with its maps and forms**: the surface `Y`, the twist `c`, the maps `pA`,
`pB`, `pC` of the three spheres to `Y` with derivatives `dA`, `dB`, `dC`, the form `tf Ω` on `Y` of a triple `Ω`, the map
`G U` glued in the chart at `e₂`, the map `gl u` glued in the charts `ψ₁`, `ψ₂`, the form `own U Φ`
glued along `U`, and the memoir's hat gluing. -/
structure P1kyNf where
  /-- The surface. -/
  Y : NodalSurface 3
  /-- The twist. -/
  c : Y.S → p1Conf3
  /-- The map of the sphere `A`. -/
  pA : S2 → Y.S
  /-- The map of the sphere `B`. -/
  pB : S2 → Y.S
  /-- The map of the sphere `C`. -/
  pC : S2 → Y.S
  /-- The derivative of `pA`. -/
  dA : S2 → E2 →L[ℝ] E2
  /-- The derivative of `pB`. -/
  dB : S2 → E2 →L[ℝ] E2
  /-- The derivative of `pC`. -/
  dC : S2 → E2 →L[ℝ] E2
  /-- The form of a triple. -/
  tf : Form E2 chain3.X → Form E2 Y
  /-- The map glued in the chart at `e₂`. -/
  G : (chain3.X.S → S2) → Y.S → S2
  /-- The map glued in the charts at the nodal values. -/
  gl : (chain3.X.S → S2) → Y.S → S2
  /-- The form glued in the chart at `e₂`. -/
  own : (chain3.X.S → S2) → Form E2 chain3.X → Form E2 Y
  /-- The memoir's hat gluing. -/
  hat : (chain3.X.S → S2) → Form E2 chain3.X → Form E2 Y → Prop

/-- **A form on the glued surface, read on the three spheres.** -/
def P1kyNf.cp (N : P1kyNf) (Ψ : Form E2 N.Y) : Form E2 chain3.X :=
  p1byMk (fun z => (Ψ (N.pA z)).comp (N.dA z)) (fun z => (Ψ (N.pB z)).comp (N.dB z))
    fun z => (Ψ (N.pC z)).comp (N.dC z)

section Types

variable (T : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
  (a : ℂ × ℂ)

/-- No gluing. -/
def p1kyNf00 : P1kyNf where
  Y := chain3Dom τ
  c := T.c
  pA := fun z => (NTSph.comp chain3.k 0 z : chain3.X.S)
  pB := fun z => (NTSph.comp chain3.k 1 z : chain3.X.S)
  pC := fun z => (NTSph.comp chain3.k 2 z : chain3.X.S)
  dA := fun _ => ContinuousLinearMap.id ℝ E2
  dB := fun _ => ContinuousLinearMap.id ℝ E2
  dC := fun _ => ContinuousLinearMap.id ℝ E2
  tf Ω := Ω
  G U := U
  gl u := u
  own _ Φ := Φ
  hat _ ξ Ξ := Ξ = ξ

/-- Gluing at the second node. -/
def p1kyNf01 (hm : P1NMarkAdm fun i => p1cdZ01 (nodeSa_c a.2) (p1cdLab τ i)) : P1kyNf where
  Y := p1NDomM _ hm
  c := p1hhC01 T a.2
  pA := fun z => (Sum.inl z : S2 ⊕ S2)
  pB := fun w => (Sum.inr w : S2 ⊕ S2)
  pC := fun w => (Sum.inr (gwIso_R (t4kI a.2 w)) : S2 ⊕ S2)
  dA := fun _ => ContinuousLinearMap.id ℝ E2
  dB := fun _ => ContinuousLinearMap.id ℝ E2
  dC := fun w => (p1kyDr (t4kI a.2 w)).comp (p1kyDI a.2 w)
  tf Ω := p1byTwo (p1byCmp 0 Ω) (p1byCmp 1 Ω)
  G U := p1cgGl01 U stdCutoff a.2
  gl u := p1kjGl01 ψ₂ u a.2
  own U Φ := p1byTwo (p1byCmp 0 Φ) (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ)))
  hat u ξ Ξ := ∃ Ξ₂ : Form E2 sphere3, P1kwHat ψ₂ a.2 (p1cgW2 u) (p1byPull1 ξ) Ξ₂ ∧
    Ξ = p1byTwo (p1byCmp 0 ξ) (p1byRot Ξ₂)

/-- Gluing at the first node. -/
def p1kyNf10 (hm : P1NMarkAdm fun i => p1cdZ10 (nodeSa_c a.1) (p1cdLab τ i)) : P1kyNf where
  Y := p1NDomM _ hm
  c := p1hhC10 T a.1
  pA := fun z => (Sum.inl (gwIso_R (t4kI a.1 z)) : S2 ⊕ S2)
  pB := fun w => (Sum.inl (gwIso_R w) : S2 ⊕ S2)
  pC := fun w => (Sum.inr w : S2 ⊕ S2)
  dA := fun z => (p1kyDr (t4kI a.1 z)).comp (p1kyDI a.1 z)
  dB := p1kyDr
  dC := fun _ => ContinuousLinearMap.id ℝ E2
  tf Ω := p1byTwo (p1byRot (p1byCmp 1 Ω)) (p1byCmp 2 Ω)
  G U := p1cgGl10 U stdCutoff a.1
  gl u := p1kjGl10 ψ₁ u a.1
  own U Φ := p1bucGf a.1 U Φ
  hat u ξ Ξ := ∃ Ξ₁ : Form E2 sphere3, P1kwHat ψ₁ a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁ ∧
    Ξ = p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ)

/-- Gluing at both nodes. -/
def p1kyNf11 (hm : Injective fun i => p1cdW (nodeSa_c a.1) (nodeSa_c a.2) (p1cdLab τ i)) :
    P1kyNf where
  Y := p1nmSph _ hm
  c := p1hhC11 T a.1 a.2
  pA := fun z => (gwIso_R (t4kI a.1 z) : S2)
  pB := fun w => (gwIso_R w : S2)
  pC := fun w => (t4kI a.2 w : S2)
  dA := fun z => (p1kyDr (t4kI a.1 z)).comp (p1kyDI a.1 z)
  dB := p1kyDr
  dC := p1kyDI a.2
  tf Ω := p1byRot (p1byCmp 1 Ω)
  G U := p1cgGl11 U stdCutoff a.1 a.2
  gl u := p1kjGl11 ψ₁ ψ₂ u a.1 a.2
  own U Φ := p1bucGl a.1 a.2 U Φ
  hat u ξ Ξ := ∃ Ξ₁ : Form E2 sphere3, P1kwHat ψ₁ a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁ ∧
    P1kwHat ψ₂ a.2 (p1kjGl10 ψ₁ u a.1) (p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ)) Ξ

/-- **The four cases.** -/
inductive P1kyNa : P1kyNf → Prop
  | n00 (h₁ : a.1 = 0) (h₂ : a.2 = 0) : P1kyNa (p1kyNf00 T τ)
  | n01 (h₁ : a.1 = 0) (h₂ : a.2 ≠ 0) (hm) : P1kyNa (p1kyNf01 T τ ψ₂ a hm)
  | n10 (h₁ : a.1 ≠ 0) (h₂ : a.2 = 0) (hm) : P1kyNa (p1kyNf10 T τ ψ₁ a hm)
  | n11 (h₁ : a.1 ≠ 0) (h₂ : a.2 ≠ 0) (hm) : P1kyNa (p1kyNf11 T τ ψ₁ ψ₂ a hm)

variable {T τ ψ₁ ψ₂ a} {N N' : P1kyNf}

/-- The case is determined by `a`. -/
lemma P1kyNa.uniq (h : P1kyNa T τ ψ₁ ψ₂ a N) (h' : P1kyNa T τ ψ₁ ψ₂ a N') : N = N' := by
  cases h <;> cases h' <;> first | rfl | contradiction

/-! ## 2. Forms on the glued surface and triples -/

lemma p1ky_id (L : E2 →L[ℝ] E2) : L.comp (ContinuousLinearMap.id ℝ E2) = L :=
  ContinuousLinearMap.comp_id L

lemma p1ky_pp (β : Form E2 sphere3) (b : ℂ) :
    (fun w : S2 => (β (gwIso_R (t4kI b w))).comp ((p1kyDr (t4kI b w)).comp (p1kyDI b w)) :
      Form E2 sphere3) = zwPull (t4kI b) (p1byRot β) :=
  funext fun _ => (ContinuousLinearMap.comp_assoc _ _ _).symm

lemma p1ky_pr (β : Form E2 sphere3) :
    (fun w : S2 => (β (gwIso_R w)).comp (p1kyDr w) : Form E2 sphere3) = p1byRot β := rfl

lemma p1ky_pI (β : Form E2 sphere3) (b : ℂ) :
    (fun w : S2 => (β (t4kI b w)).comp (p1kyDI b w) : Form E2 sphere3) = zwPull (t4kI b) β := rfl

lemma p1ky_pid (β : Form E2 sphere3) :
    (fun w : S2 => (β w).comp (ContinuousLinearMap.id ℝ E2) : Form E2 sphere3) = β :=
  funext fun _ => p1ky_id _

lemma p1ky_cp00 (Ψ : Form E2 chain3.X) : (p1kyNf00 T τ).cp Ψ = Ψ := by
  refine p1by_ext fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact p1ky_pid (p1byCmp 0 Ψ)
  · exact p1ky_pid (p1byCmp 1 Ψ)
  · exact p1ky_pid (p1byCmp 2 Ψ)

lemma p1ky_cp01 (hm) (α β : Form E2 sphere3) : (p1kyNf01 T τ ψ₂ a hm).cp (p1byTwo α β) =
    p1byMk α β (zwPull (t4kI a.2) (p1byRot β)) := by
  refine p1by_ext fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact p1ky_pid α
  · exact p1ky_pid β
  · exact p1ky_pp β a.2

lemma p1ky_cp10 (hm) (α β : Form E2 sphere3) : (p1kyNf10 T τ ψ₁ a hm).cp (p1byTwo α β) =
    p1byMk (zwPull (t4kI a.1) (p1byRot α)) (p1byRot α) β := by
  refine p1by_ext fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact p1ky_pp α a.1
  · exact p1ky_pr α
  · exact p1ky_pid β

lemma p1ky_cp11 (hm) (α : Form E2 sphere3) : (p1kyNf11 T τ ψ₁ ψ₂ a hm).cp α =
    p1byMk (zwPull (t4kI a.1) (p1byRot α)) (p1byRot α) (zwPull (t4kI a.2) α) := by
  refine p1by_ext fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact p1ky_pp α a.1
  · exact p1ky_pr α
  · exact p1ky_pI α a.2

lemma p1ky_two_eta (Ψ : Form E2 twoSpheres) :
    ∃ α β : Form E2 sphere3, Ψ = p1byTwo α β :=
  ⟨fun z => Ψ (Sum.inl z), fun z => Ψ (Sum.inr z), funext fun x => by rcases x with x | x <;> rfl⟩

lemma P1kyNa.cpt (h : P1kyNa T τ ψ₁ ψ₂ a N) (hl : P1kyLg a) (Ψ : Form E2 N.Y) :
    P1kyCpt a (N.cp Ψ) := by
  cases h with
  | n00 h₁ h₂ => exact ⟨fun h => absurd h₁ h, fun h => absurd h₂ h⟩
  | n01 h₁ h₂ hm =>
    obtain ⟨α, β, rfl⟩ := p1ky_two_eta Ψ
    rw [p1ky_cp01]
    exact ⟨fun h => absurd h₁ h, fun _ => rfl⟩
  | n10 h₁ h₂ hm =>
    obtain ⟨α, β, rfl⟩ := p1ky_two_eta Ψ
    rw [p1ky_cp10]
    exact ⟨fun _ => (zwPull_I_I ⟨h₁, hl.half₁⟩ (p1byRot α)).symm, fun h => absurd h₂ h⟩
  | n11 h₁ h₂ hm =>
    refine (p1ky_cp11 (T := T) (ψ₁ := ψ₁) (ψ₂ := ψ₂) hm Ψ).symm ▸ ⟨fun _ => ?_, fun _ => ?_⟩
    · exact (zwPull_I_I ⟨h₁, hl.half₁⟩ (p1byRot Ψ)).symm
    · exact congrArg (zwPull (t4kI a.2)) (p1byRot_rot Ψ).symm

lemma P1kyNa.tc (h : P1kyNa T τ ψ₁ ψ₂ a N) (Ψ : Form E2 N.Y) : N.tf (N.cp Ψ) = Ψ := by
  cases h with
  | n00 h₁ h₂ => exact p1ky_cp00 Ψ
  | n01 h₁ h₂ hm =>
    obtain ⟨α, β, rfl⟩ := p1ky_two_eta Ψ
    rw [p1ky_cp01]; rfl
  | n10 h₁ h₂ hm =>
    obtain ⟨α, β, rfl⟩ := p1ky_two_eta Ψ
    rw [p1ky_cp10]
    exact congrArg (fun α' => p1byTwo α' β) (p1byRot_rot α)
  | n11 h₁ h₂ hm =>
    exact (congrArg (p1kyNf11 T τ ψ₁ ψ₂ a hm).tf (p1ky_cp11 hm Ψ)).trans (p1byRot_rot Ψ)

lemma p1ky_mk_eq {α β γ : Form E2 sphere3} {Ω : Form E2 chain3.X} (h0 : α = p1byCmp 0 Ω)
    (h1 : β = p1byCmp 1 Ω) (h2 : γ = p1byCmp 2 Ω) : p1byMk α β γ = Ω := by
  refine p1by_ext fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

lemma P1kyNa.ct (h : P1kyNa T τ ψ₁ ψ₂ a N) (hl : P1kyLg a) {Ω : Form E2 chain3.X}
    (hΩ : P1kyCpt a Ω) : N.cp (N.tf Ω) = Ω := by
  have eA : a.1 ≠ 0 → zwPull (t4kI a.1) (p1byRot (p1byRot (p1byCmp 1 Ω))) = p1byCmp 0 Ω :=
    fun h₁ => by rw [p1byRot_rot, hΩ.c₁ h₁, zwPull_I_I ⟨h₁, hl.half₁⟩]
  cases h with
  | n00 h₁ h₂ => exact p1ky_cp00 Ω
  | n01 h₁ h₂ hm => exact (p1ky_cp01 hm _ _).trans (p1ky_mk_eq rfl rfl (hΩ.c₂ h₂).symm)
  | n10 h₁ h₂ hm => exact (p1ky_cp10 hm _ _).trans (p1ky_mk_eq (eA h₁) (p1byRot_rot _) rfl)
  | n11 h₁ h₂ hm =>
    exact (p1ky_cp11 hm _).trans (p1ky_mk_eq (eA h₁) (p1byRot_rot _) (hΩ.c₂ h₂).symm)

lemma p1ky_anti_r {q : S2} {L : E2 →L[ℝ] E2} {w : S2}
    (h : L ∈ sphere3.antiLinearForms jStd q (gwIso_R w)) :
    L.comp (p1kyDr w) ∈ sphere3.antiLinearForms jStd q w :=
  p1ky_rot_anti (ξ := fun _ => L) h

lemma p1ky_anti_I {q : S2} {L : E2 →L[ℝ] E2} {b : ℂ} {w : S2}
    (h : L ∈ sphere3.antiLinearForms jStd q (t4kI b w)) :
    L.comp (p1kyDI b w) ∈ sphere3.antiLinearForms jStd q w :=
  p1kw_pull_anti (ζ := fun _ => L) h

lemma p1ky_anti_rI {q : S2} {L : E2 →L[ℝ] E2} {b : ℂ} {w : S2}
    (h : L ∈ sphere3.antiLinearForms jStd q (gwIso_R (t4kI b w))) :
    L.comp ((p1kyDr (t4kI b w)).comp (p1kyDI b w)) ∈ sphere3.antiLinearForms jStd q w := by
  rw [← ContinuousLinearMap.comp_assoc]; exact p1ky_anti_I (p1ky_anti_r h)

lemma p1ky_anti_to (X : NodalSurface 3) (x : X.S) {q y : S2} {L : E2 →L[ℝ] E2}
    (hj : X.j.J x = jStdMap y) (h : L ∈ X.antiLinearForms jStd q x) :
    L ∈ sphere3.antiLinearForms jStd q y := by
  refine p1kw_anti_iff.2 fun v => ?_
  have k := (NodalSurface.mem_antiLinearForms jStd X).1 h v
  rw [hj] at k; exact k

lemma p1ky_j0 (v : Fin 3) (z : S2) :
    (chain3Dom τ).j.J (NTSph.comp chain3.k v z) = jStdMap z := by
  rcases p1cec_fin3 v with rfl | rfl | rfl <;> rfl

lemma p1ky_j1 {z : Fin 3 → S22} (hm : P1NMarkAdm z) (y : S2) :
    (p1NDomM _ hm).j.J (Sum.inl y) = jStdMap y := rfl

lemma p1ky_j2 {z : Fin 3 → S22} (hm : P1NMarkAdm z) (y : S2) :
    (p1NDomM _ hm).j.J (Sum.inr y) = jStdMap y := rfl

lemma p1ky_j3 {z : Fin 3 → S2} (hm : Injective z) (y : S2) :
    (p1nmSph _ hm).j.J y = jStdMap y := rfl

/-- Anti-linear maps are anti-linear after the maps of the three spheres. -/
lemma P1kyNa.anti (h : P1kyNa T τ ψ₁ ψ₂ a N) (z q : S2) {L : E2 →L[ℝ] E2} :
    (L ∈ N.Y.antiLinearForms jStd q (N.pA z) →
      L.comp (N.dA z) ∈ sphere3.antiLinearForms jStd q z) ∧
    (L ∈ N.Y.antiLinearForms jStd q (N.pB z) →
      L.comp (N.dB z) ∈ sphere3.antiLinearForms jStd q z) ∧
    (L ∈ N.Y.antiLinearForms jStd q (N.pC z) →
      L.comp (N.dC z) ∈ sphere3.antiLinearForms jStd q z) := by
  have i : ∀ {y : S2}, L ∈ sphere3.antiLinearForms jStd q y →
      L.comp (ContinuousLinearMap.id ℝ E2) ∈ sphere3.antiLinearForms jStd q y := fun k => by
    rw [p1ky_id]; exact k
  cases h with
  | n00 h₁ h₂ =>
    have k : ∀ v : Fin 3, L ∈ (chain3Dom τ).antiLinearForms jStd q (NTSph.comp chain3.k v z) →
        L ∈ sphere3.antiLinearForms jStd q z := fun v =>
      p1ky_anti_to (y := z) (chain3Dom τ) _ (p1ky_j0 v z)
    exact ⟨fun h => i (k 0 h), fun h => i (k 1 h), fun h => i (k 2 h)⟩
  | n01 h₁ h₂ hm =>
    have l : ∀ y : S2, L ∈ (p1NDomM _ hm).antiLinearForms jStd q (Sum.inl y) →
        L ∈ sphere3.antiLinearForms jStd q y := fun y => p1ky_anti_to (y := y) _ _ (p1ky_j1 hm y)
    have r : ∀ y : S2, L ∈ (p1NDomM _ hm).antiLinearForms jStd q (Sum.inr y) →
        L ∈ sphere3.antiLinearForms jStd q y := fun y => p1ky_anti_to (y := y) _ _ (p1ky_j2 hm y)
    exact ⟨fun h => i (l z h), fun h => i (r z h), fun h => p1ky_anti_rI (r (gwIso_R (t4kI a.2 z)) h)⟩
  | n10 h₁ h₂ hm =>
    have l : ∀ y : S2, L ∈ (p1NDomM _ hm).antiLinearForms jStd q (Sum.inl y) →
        L ∈ sphere3.antiLinearForms jStd q y := fun y => p1ky_anti_to (y := y) _ _ (p1ky_j1 hm y)
    have r : ∀ y : S2, L ∈ (p1NDomM _ hm).antiLinearForms jStd q (Sum.inr y) →
        L ∈ sphere3.antiLinearForms jStd q y := fun y => p1ky_anti_to (y := y) _ _ (p1ky_j2 hm y)
    exact ⟨fun h => p1ky_anti_rI (l (gwIso_R (t4kI a.1 z)) h), fun h => p1ky_anti_r (l (gwIso_R z) h),
      fun h => i (r z h)⟩
  | n11 h₁ h₂ hm =>
    have l : ∀ y : S2, L ∈ (p1nmSph _ hm).antiLinearForms jStd q y →
        L ∈ sphere3.antiLinearForms jStd q y := fun y => p1ky_anti_to (y := y) _ _ (p1ky_j3 hm y)
    exact ⟨fun h => p1ky_anti_rI (l (gwIso_R (t4kI a.1 z)) h), fun h => p1ky_anti_r (l (gwIso_R z) h),
      fun h => p1ky_anti_I (l (t4kI a.2 z) h)⟩

end Types

/-! ## 3. Compatible triples are determined by the parts which are used -/

section Uniq

variable {a : ℂ × ℂ} {Ω Ω' : Form E2 chain3.X}

lemma p1ky_pull_eq {b : ℂ} {ξ ζ : Form E2 sphere3} {w : S2} (h : ξ (t4kI b w) = ζ (t4kI b w)) :
    zwPull (t4kI b) ξ w = zwPull (t4kI b) ζ w :=
  congrArg (fun L : E2 →L[ℝ] E2 => L.comp (p1kyDI b w)) h

/-- **Two compatible triples which agree on the parts which are used are equal.** -/
theorem p1ky_eq_of (L : P1kyLg a) (h : P1kyCpt a Ω) (h' : P1kyCpt a Ω') (e : P1kyEq a Ω Ω') :
    Ω = Ω' := by
  have eA : a.1 ≠ 0 → ∀ {Ω : Form E2 chain3.X}, P1kyCpt a Ω →
      p1byCmp 0 Ω = zwPull (t4kI a.1) (p1byCmp 1 Ω) := fun h₁ Ω h => by
    rw [h.c₁ h₁, zwPull_I_I ⟨h₁, L.half₁⟩]
  have eB : a.2 ≠ 0 → ∀ {Ω : Form E2 chain3.X}, P1kyCpt a Ω →
      p1byRot (p1byCmp 1 Ω) = zwPull (t4kI a.2) (p1byCmp 2 Ω) := fun h₂ Ω h => by
    rw [h.c₂ h₂, zwPull_I_I ⟨h₂, L.half₂⟩]
  have kB : p1byCmp 1 Ω = p1byCmp 1 Ω' := funext fun w : S2 => by
    by_cases hh : -1 / 2 ≤ p1nsHt w
    · by_cases hw : w ∈ p1bxWm a.1
      · exact e.B₁ w hw hh
      · obtain ⟨h₁, h2⟩ := not_or.1 hw
        rw [h.c₁ h₁, h'.c₁ h₁]
        refine p1ky_pull_eq (e.A _ (Or.inr ?_))
        rw [not_not.1 h2]; exact one_ne_zero
    · have hr := p1bv_ht_R w
      refine p1ky_rot_back ?_
      by_cases hw : gwIso_R w ∈ p1bxWp a.2
      · exact e.B₂ _ hw (by linarith)
      · obtain ⟨h₂, h2⟩ := not_or.1 hw
        rw [eB h₂ h, eB h₂ h']
        refine p1ky_pull_eq (e.C _ (Or.inr ?_))
        rw [t4kI_invol ⟨h₂, L.half₂⟩, not_not.1 h2]; exact zero_ne_one
  refine p1by_ext fun v => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · by_cases h₁ : a.1 = 0
    · exact funext fun z : S2 => e.A z (Or.inl h₁)
    · rw [eA h₁ h, eA h₁ h', kB]
  · exact kB
  · by_cases h₂ : a.2 = 0
    · exact funext fun z : S2 => e.C z (Or.inl h₂)
    · rw [h.c₂ h₂, h'.c₂ h₂, kB]

end Uniq

/-! ## 4. The parts which are used -/

/-- **A map of the three spheres, read on the parts which are used**: on `A` and on `B` at height
`≥ -1/2` by `gA`, `gB`, on `B` turned by `r` at height `≥ -1/2` and on `C` by `gB'`, `gC`. -/
structure P1kyMp {Z : Type} (a : ℂ × ℂ) (fA fB fC : S2 → Z) (gA gB gB' gC : S2 → Z) : Prop where
  A : ∀ z ∈ p1bxWp a.1, fA z = gA z
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w → fB w = gB w
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z → fB (gwIso_R z) = gB' z
  C : ∀ w ∈ p1bxWm a.2, fC w = gC w

/-- **The twist on the parts of the necks.** -/
structure P1kyTg (T : P1hdTw chain3.X) (a : ℂ × ℂ) : Prop where
  P₁ : a.1 ≠ 0 → ∀ y ∈ p1bxWp a.1, p1hfC (p1hhT1 T) a.1 y = (p1hhT1 T).c (Sum.inl y)
  M₁ : a.1 ≠ 0 → ∀ w ∈ p1bxWm a.1, p1hfC (p1hhT1 T) a.1 (t4kI a.1 w) = (p1hhT1 T).c (Sum.inr w)
  P₂ : a.2 ≠ 0 → ∀ y ∈ p1bxWp a.2, p1hfC (p1hhT2 T) a.2 y = (p1hhT2 T).c (Sum.inl y)
  M₂ : a.2 ≠ 0 → ∀ w ∈ p1bxWm a.2, p1hfC (p1hhT2 T) a.2 (t4kI a.2 w) = (p1hhT2 T).c (Sum.inr w)
  s : a.1 ≠ 0 → a.2 ≠ 0 → ∀ y,
    (zyB a.2 y = 1 → p1hhC11 T a.1 a.2 y = p1hfC (p1hhT1 T) a.1 (p1byS2 a.1 y)) ∧
      (zyB a.2 y ≠ 1 → p1hhC11 T a.1 a.2 y = p1hfC (p1hhT2 T) a.2 y)

section Use

variable {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {a : ℂ × ℂ} {N : P1kyNf} (L : P1kyLg a)

lemma p1ky_flip (w : S2) : (rotS ntFlip w : S2) = gwIso_R w := (p1cg_R_eq_flip w).symm

lemma p1ky_S_r (h₁ : a.1 ≠ 0) (hh : ‖a.1‖ < 1 / 2) (w : S2) :
    p1byS2 a.1 (gwIso_R w) = t4kI a.1 w := by
  rw [p1buc7_S_pt ⟨h₁, hh⟩, gwIso_R_R]

include L in
lemma p1ky_u1 (h₁ : a.1 ≠ 0) {z : S2} (hz : z ∈ p1bxWp a.1) :
    a.2 = 0 ∨ zyB a.2 (gwIso_R (t4kI a.1 z)) = 1 := by
  have k := p1ky_high' ⟨h₁, L.half₁⟩ (L.len₁ h₁) (hz.resolve_left h₁)
  have k' := p1bv_ht_R (t4kI a.1 z)
  exact p1ky_lowP L.len₂ (by linarith)

include L in
lemma p1ky_u2 {w : S2} (hh : -1 / 2 ≤ p1nsHt w) : a.2 = 0 ∨ zyB a.2 (gwIso_R w) = 1 := by
  have k := p1bv_ht_R w
  exact p1ky_lowP L.len₂ (by linarith)

include L in
lemma p1ky_u3 {z : S2} (hh : -1 / 2 ≤ p1nsHt z) :
    gwIso_R z ∈ p1bxWm a.1 ∧ (a.1 = 0 ∨ zyB a.1 (t4kI a.1 (gwIso_R z)) = 0) := by
  have k := p1bv_ht_R z
  exact ⟨p1ky_lowM_mem L.half₁ L.len₁ (by linarith), p1ky_lowM L.half₁ L.len₁ (by linarith)⟩

include L in
lemma p1ky_u4 (h₂ : a.2 ≠ 0) {w : S2} (hw : w ∈ p1bxWm a.2) : P1byNr (t4kI a.2 w) :=
  p1by_nr_ht (by linarith [p1ky_high (L.len₂ h₂) (hw.resolve_left h₂)])

include L in
/-- **The twist of the glued surface.** -/
theorem P1kyNa.mp_c (h : P1kyNa T τ ψ₁ ψ₂ a N) (H : P1kyTg T a) :
    P1kyMp a (fun z => N.c (N.pA z)) (fun z => N.c (N.pB z)) (fun z => N.c (N.pC z))
      (fun z => (p1hhT1 T).c (Sum.inl z))
      (fun w => (p1hhT1 T).c (Sum.inr w)) (fun z => (p1hhT2 T).c (Sum.inl z))
      fun w => (p1hhT2 T).c (Sum.inr w) := by
  have fl : ∀ z : S2, p1hhCmp T 1 (gwIso_R z) = (p1hhT2 T).c (Sum.inl z) := fun z =>
    congrArg (p1hhCmp T 1) (p1cg_R_eq_flip z)
  cases h with
  | n00 h₁ h₂ => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun z _ _ => fl z, fun _ _ => rfl⟩
  | n01 h₁ h₂ hm =>
    refine ⟨fun _ _ => rfl, fun w _ hh => ?_, fun z hz _ => ?_, fun w hw => ?_⟩
    · change p1hfC (p1hhT2 T) a.2 (gwIso_R w) = _
      rw [H.P₂ h₂ _ (Or.inr (by rw [(p1ky_u2 L hh).resolve_left h₂]; exact one_ne_zero)), ← fl,
        gwIso_R_R]
      rfl
    · change p1hfC (p1hhT2 T) a.2 (gwIso_R (gwIso_R z)) = _
      rw [gwIso_R_R]; exact H.P₂ h₂ z hz
    · change p1hfC (p1hhT2 T) a.2 (gwIso_R (gwIso_R (t4kI a.2 w))) = _
      rw [gwIso_R_R]; exact H.M₂ h₂ w hw
  | n10 h₁ h₂ hm =>
    refine ⟨fun z hz => ?_, fun w hw _ => ?_, fun z _ hh => ?_, fun _ _ => rfl⟩
    · change p1hfC (p1hhT1 T) a.1 (p1byS2 a.1 (gwIso_R (t4kI a.1 z))) = _
      rw [p1ky_S_r h₁ L.half₁, t4kI_invol ⟨h₁, L.half₁⟩]; exact H.P₁ h₁ z hz
    · change p1hfC (p1hhT1 T) a.1 (p1byS2 a.1 (gwIso_R w)) = _
      rw [p1ky_S_r h₁ L.half₁]; exact H.M₁ h₁ w hw
    · change p1hfC (p1hhT1 T) a.1 (p1byS2 a.1 (gwIso_R (gwIso_R z))) = _
      rw [p1ky_S_r h₁ L.half₁, H.M₁ h₁ _ (p1ky_u3 L hh).1]
      exact fl z
  | n11 h₁ h₂ hm =>
    refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
    · change p1hhC11 T a.1 a.2 (gwIso_R (t4kI a.1 z)) = _
      rw [(H.s h₁ h₂ _).1 ((p1ky_u1 L h₁ hz).resolve_left h₂), p1ky_S_r h₁ L.half₁,
        t4kI_invol ⟨h₁, L.half₁⟩]
      exact H.P₁ h₁ z hz
    · change p1hhC11 T a.1 a.2 (gwIso_R w) = _
      rw [(H.s h₁ h₂ _).1 ((p1ky_u2 L hh).resolve_left h₂), p1ky_S_r h₁ L.half₁]
      exact H.M₁ h₁ w hw
    · change p1hhC11 T a.1 a.2 (gwIso_R (gwIso_R z)) = _
      by_cases h1 : zyB a.2 z = 1
      · rw [(H.s h₁ h₂ _).1 (by rw [gwIso_R_R]; exact h1), p1ky_S_r h₁ L.half₁,
          H.M₁ h₁ _ (p1ky_u3 L hh).1]
        exact fl z
      · rw [gwIso_R_R, (H.s h₁ h₂ _).2 h1]; exact H.P₂ h₂ z hz
    · change p1hhC11 T a.1 a.2 (t4kI a.2 w) = _
      rw [(H.s h₁ h₂ _).2 (hw.resolve_left h₂)]; exact H.M₂ h₂ w hw

variable {U : chain3.X.S → S2} (hB : ∀ w, p1cgCmp U 1 w ∈ (φp).source)
  (hC : ∀ w, p1cgCmp U 2 w ∈ (φp).source)

include L hB hC in
/-- **The glued map in the chart at `e₂`.** -/
theorem P1kyNa.mp_G (h : P1kyNa T τ ψ₁ ψ₂ a N) :
    P1kyMp a (fun z => N.G U (N.pA z)) (fun z => N.G U (N.pB z)) (fun z => N.G U (N.pC z))
      (p1bucPm a.1 (p1cgW1 U)) (p1bucMm a.1 (p1cgW1 U))
      (p1bucPm a.2 (p1cgW2 U)) (p1bucMm a.2 (p1cgW2 U)) := by
  have fl : ∀ z : S2, p1cgCmp U 1 (gwIso_R z) = p1cgW2 U (Sum.inl z) := fun z =>
    congrArg (p1cgCmp U 1) (p1cg_R_eq_flip z)
  have r1 : ∀ w : S2, -1 / 2 ≤ p1nsHt w → p1bucPm a.2 (p1cgW2 U) (gwIso_R w) = p1cgCmp U 1 w :=
    fun w hh => by rw [p1buc6_mfar (p1ky_u2 L hh), ← fl, gwIso_R_R]
  have r2 : ∀ z : S2, -1 / 2 ≤ p1nsHt z → p1bucMm a.1 (p1cgW1 U) (gwIso_R z) = p1cgCmp U 1 (gwIso_R z) :=
    fun z hh => p1buc6_mfar' L.half₁ (hB _) (p1ky_u3 L hh).2
  cases h with
  | n00 h₁ h₂ =>
    exact ⟨fun z _ => (p1buc6_Pm0 (W := p1cgW1 U) h₁ z).symm,
      fun w _ _ => (p1buc6_Mm0 (W := p1cgW1 U) h₁ w).symm,
      fun z _ _ => (fl z).trans (p1buc6_Pm0 (W := p1cgW2 U) h₂ z).symm,
      fun w _ => (p1buc6_Mm0 (W := p1cgW2 U) h₂ w).symm⟩
  | n01 h₁ h₂ hm =>
    refine ⟨fun z _ => (p1buc6_Pm0 (W := p1cgW1 U) h₁ z).symm, fun w _ hh => ?_, fun z hz _ => ?_,
      fun w hw => ?_⟩
    · change p1NGl stdCutoff a.2 (p1cgW2 U) (gwIso_R w) = _
      rw [← p1buc6_Pm1 h₂, r1 w hh, p1buc6_Mm0 h₁]; rfl
    · change p1NGl stdCutoff a.2 (p1cgW2 U) (gwIso_R (gwIso_R z)) = _
      rw [gwIso_R_R, p1buc6_Pm1 h₂]
    · change p1NGl stdCutoff a.2 (p1cgW2 U) (gwIso_R (gwIso_R (t4kI a.2 w))) = _
      rw [gwIso_R_R, p1buc6_Mm1 h₂]
  | n10 h₁ h₂ hm =>
    refine ⟨fun z hz => ?_, fun w hw _ => ?_, fun z _ hh => ?_,
      fun w _ => (p1buc6_Mm0 (W := p1cgW2 U) h₂ w).symm⟩
    · change p1NGl stdCutoff a.1 (p1cgW1 U) (p1byS2 a.1 (gwIso_R (t4kI a.1 z))) = _
      rw [p1ky_S_r h₁ L.half₁, t4kI_invol ⟨h₁, L.half₁⟩, p1buc6_Pm1 h₁]
    · change p1NGl stdCutoff a.1 (p1cgW1 U) (p1byS2 a.1 (gwIso_R w)) = _
      rw [p1ky_S_r h₁ L.half₁, p1buc6_Mm1 h₁]
    · change p1NGl stdCutoff a.1 (p1cgW1 U) (p1byS2 a.1 (gwIso_R (gwIso_R z))) = _
      rw [p1ky_S_r h₁ L.half₁, ← p1buc6_Mm1 h₁, r2 z hh, p1buc6_Pm0 h₂]; exact fl z
  | n11 h₁ h₂ hm =>
    have low : ∀ y : S2, zyB a.2 y = 1 → p1cgGl11 U stdCutoff a.1 a.2 y =
        p1NGl stdCutoff a.1 (p1cgW1 U) (p1byS2 a.1 y) := fun y hy =>
      (p1buc6_Pm1 h₂ y).symm.trans (p1buc6_mfar (Or.inr hy))
    have near : ∀ y : S2, P1byNr y → p1cgGl11 U stdCutoff a.1 a.2 y = p1bucPm a.2 (p1cgW2 U) y :=
      fun y hy => (p1buc6_Pm1 h₂ y).symm.trans
        (p1buc7_near (Φ := 0) ⟨h₁, L.half₁⟩ hB L.half₂ hy).1
    refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
    · change p1cgGl11 U stdCutoff a.1 a.2 (gwIso_R (t4kI a.1 z)) = _
      rw [low _ ((p1ky_u1 L h₁ hz).resolve_left h₂), p1ky_S_r h₁ L.half₁,
        t4kI_invol ⟨h₁, L.half₁⟩, p1buc6_Pm1 h₁]
    · change p1cgGl11 U stdCutoff a.1 a.2 (gwIso_R w) = _
      rw [low _ ((p1ky_u2 L hh).resolve_left h₂), p1ky_S_r h₁ L.half₁, p1buc6_Mm1 h₁]
    · change p1cgGl11 U stdCutoff a.1 a.2 (gwIso_R (gwIso_R z)) = _
      by_cases hn : 0 < p1nsHt z
      · rw [gwIso_R_R]; exact near z (p1by_nr_ht hn)
      · have hl := p1ky_lowP L.len₂ (z := z) (by linarith)
        rw [low _ (by rw [gwIso_R_R]; exact hl.resolve_left h₂), p1ky_S_r h₁ L.half₁,
          ← p1buc6_Mm1 h₁, r2 z hh, p1buc6_mfar hl]
        exact fl z
    · change p1cgGl11 U stdCutoff a.1 a.2 (t4kI a.2 w) = _
      rw [near _ (p1ky_u4 L h₂ hw), p1buc6_Mm1 h₂, p1buc6_Pm1 h₂]

end Use

end GWMemoir
