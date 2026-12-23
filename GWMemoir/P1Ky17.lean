import GWMemoir.P1Ky16
import GWMemoir.P1Kw23

/-!
# The memoir's bundle charts at a centre with two nodes: the forms for a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for the target `(S², J)`, with `ψ : (S², jStd) → (S², J)` biholomorphic, and the chain of
three spheres.

* `P1kyNaJ`: the glued surfaces with the memoir's hat gluing for forms anti-linear for `J`;
* `P1kyRpJ`: the forms of the memoir's bundle chart for `J`; **`p1kyRpJ_iff`**: they are the forms
  `dψ ∘ ζ` for the forms `ζ` of the chart for `jStd` with the pulled back data;
* **`P1jcUnif.cenC`**: a centre `ψ ∘ u` with two nodes gives the centre `u` with the pulled back
  data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-! ## 1. The hat gluing for `J` -/

section Na

variable (J) (T : P1hdTw chain3.X) (lab : Equiv.Perm (Fin 3)) (χ₁ χ₂ : OpenPartialHomeomorph S2 E2)
  (a : ℂ × ℂ)

/-- Gluing at the second node, for forms anti-linear for `J`. -/
def p1kyNfJ01 (hm : P1NMarkAdm fun i => p1cdZ01 (nodeSa_c a.2) (p1cdLab lab i)) : P1kyNf :=
  { p1kyNf01 T lab χ₂ a hm with
    hat := fun u ξ Ξ => ∃ Ξ₂ : Form E2 sphere3, P1kwHatJ J χ₂ a.2 (p1cgW2 u) (p1byPull1 ξ) Ξ₂ ∧
      Ξ = p1byTwo (p1byCmp 0 ξ) (p1byRot Ξ₂) }

/-- Gluing at the first node, for forms anti-linear for `J`. -/
def p1kyNfJ10 (hm : P1NMarkAdm fun i => p1cdZ10 (nodeSa_c a.1) (p1cdLab lab i)) : P1kyNf :=
  { p1kyNf10 T lab χ₁ a hm with
    hat := fun u ξ Ξ => ∃ Ξ₁ : Form E2 sphere3, P1kwHatJ J χ₁ a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁ ∧
      Ξ = p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ) }

/-- Gluing at both nodes, for forms anti-linear for `J`. -/
def p1kyNfJ11 (hm : Injective fun i => p1cdW (nodeSa_c a.1) (nodeSa_c a.2) (p1cdLab lab i)) :
    P1kyNf :=
  { p1kyNf11 T lab χ₁ χ₂ a hm with
    hat := fun u ξ Ξ => ∃ Ξ₁ : Form E2 sphere3, P1kwHatJ J χ₁ a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁ ∧
      P1kwHatJ J χ₂ a.2 (p1kjGl10 χ₁ u a.1) (p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ)) Ξ }

/-- **The four cases for `J`**: the surfaces and the glued maps of `GWMemoir.P1kyNa`, with the hat
gluing of forms anti-linear for `J`. -/
inductive P1kyNaJ : P1kyNf → Prop
  | n00 (h₁ : a.1 = 0) (h₂ : a.2 = 0) : P1kyNaJ (p1kyNf00 T lab)
  | n01 (h₁ : a.1 = 0) (h₂ : a.2 ≠ 0) (hm) : P1kyNaJ (p1kyNfJ01 J T lab χ₂ a hm)
  | n10 (h₁ : a.1 ≠ 0) (h₂ : a.2 = 0) (hm) : P1kyNaJ (p1kyNfJ10 J T lab χ₁ a hm)
  | n11 (h₁ : a.1 ≠ 0) (h₂ : a.2 ≠ 0) (hm) : P1kyNaJ (p1kyNfJ11 J T lab χ₁ χ₂ a hm)

end Na

/-! ## 2. The glued maps and forms -/

section Glue

variable (χ₁ χ₂ : OpenPartialHomeomorph S2 E2) (u : chain3.X.S → S2) (ξ : Form E2 chain3.X)

lemma p1kyJ_W1 : p1cgW1 (fun z => U.ψ (u z)) = fun z => U.ψ (p1cgW1 u z) :=
  funext fun z => by rcases z with z | z <;> rfl

lemma p1kyJ_W2 : p1cgW2 (fun z => U.ψ (u z)) = fun z => U.ψ (p1cgW2 u z) :=
  funext fun z => by rcases z with z | z <;> rfl

lemma p1kyJ_gl10 (a : ℂ) : p1kjGl10 χ₁ (fun z => U.ψ (u z)) a =
    fun y => U.ψ (p1kjGl10 (U.pc χ₁) u a y) := funext fun y => by
  rcases y with y | y
  · change p1kjGl χ₁ stdCutoff a (p1cgW1 fun z => U.ψ (u z)) (p1cgSc a y) = _
    rw [p1kyJ_W1]; exact (U.pc_gl χ₁ _ a _ _).symm
  · rfl

lemma p1kyJ_gl01 (a : ℂ) : p1kjGl01 χ₂ (fun z => U.ψ (u z)) a =
    fun y => U.ψ (p1kjGl01 (U.pc χ₂) u a y) := funext fun y => by
  rcases y with y | y
  · rfl
  · change p1kjGl χ₂ stdCutoff a (p1cgW2 fun z => U.ψ (u z)) (gwIso_R y) = _
    rw [p1kyJ_W2]; exact (U.pc_gl χ₂ _ a _ _).symm

lemma p1kyJ_gl11 (a₁ a₂ : ℂ) : p1kjGl11 χ₁ χ₂ (fun z => U.ψ (u z)) a₁ a₂ =
    fun y => U.ψ (p1kjGl11 (U.pc χ₁) (U.pc χ₂) u a₁ a₂ y) := funext fun y => by
  change p1kjGl χ₂ stdCutoff a₂ (p1kjGl10 χ₁ (fun z => U.ψ (u z)) a₁) y = _
  rw [p1kyJ_gl10]; exact (U.pc_gl χ₂ _ a₂ _ _).symm

lemma p1kyJ_pull0 : p1byPull0 (U.Df u ξ) = U.Df (p1cgW1 u) (p1byPull0 ξ) :=
  funext fun z => by rcases z with z | z <;> rfl

lemma p1kyJ_pull1 : p1byPull1 (U.Df u ξ) = U.Df (p1cgW2 u) (p1byPull1 ξ) :=
  funext fun z => by
    rcases z with z | z
    · have k : ∀ (q : S2) (_ : q = gwIso_R z) (A B : E2 →L[ℝ] E2),
          ((p1jcD U.ψ (u (NTSph.comp chain3.k 1 (gwIso_R z)))).comp A).comp B =
            (p1jcD U.ψ (u (NTSph.comp chain3.k 1 q))).comp (A.comp B) := by
        rintro _ rfl A B; exact ContinuousLinearMap.comp_assoc _ _ _
      exact k (rotS ntFlip z) (p1cg_R_eq_flip z).symm _ _
    · rfl

lemma p1kyJ_two10 (a : ℂ) (Ξ : Form E2 sphere3) :
    p1byTwo (zwPull (p1byS2 a) (U.Df (Y := sphere3) (p1kjGl (U.pc χ₁) stdCutoff a (p1cgW1 u)) Ξ))
      (p1byCmp 2 (U.Df u ξ)) = U.Df (p1kjGl10 (U.pc χ₁) u a)
        (p1byTwo (zwPull (p1byS2 a) Ξ) (p1byCmp 2 ξ)) :=
  funext fun z => by
    rcases z with z | z
    · exact ContinuousLinearMap.comp_assoc _ _ _
    · rfl

lemma p1kyJ_two01 (a : ℂ) (Ξ : Form E2 sphere3) :
    p1byTwo (p1byCmp 0 (U.Df u ξ))
      (p1byRot (U.Df (Y := sphere3) (p1kjGl (U.pc χ₂) stdCutoff a (p1cgW2 u)) Ξ)) =
      U.Df (p1kjGl01 (U.pc χ₂) u a) (p1byTwo (p1byCmp 0 ξ) (p1byRot Ξ)) :=
  funext fun z => by
    rcases z with z | z
    · rfl
    · exact ContinuousLinearMap.comp_assoc _ _ _

lemma p1kyJ_Df_inj {n : ℕ} {Y : NodalSurface n} (u : Y.S → S2) {ξ ξ' : Form E2 Y} :
    U.Df u ξ = U.Df u ξ' ↔ ξ = ξ' :=
  ⟨fun h => funext fun y => (U.D_eq _ _ _).1 (congrFun h y), fun h => h ▸ rfl⟩

variable {a : ℂ × ℂ} (T : P1hdTw chain3.X) (lab : Equiv.Perm (Fin 3))

lemma p1kyJ_hat01 (h₂ : a.2 ∈ t4kΛ) (hm) (Ξ : Form E2 (p1kyNf01 T lab (U.pc χ₂) a hm).Y) :
    (p1kyNfJ01 J T lab χ₂ a hm).hat (fun z => U.ψ (u z)) (U.Df u ξ)
      (U.Df (p1kjGl01 (U.pc χ₂) u a.2) Ξ) ↔ (p1kyNf01 T lab (U.pc χ₂) a hm).hat u ξ Ξ := by
  change (∃ Ξ₂ : Form E2 sphere3, P1kwHatJ J χ₂ a.2 (p1cgW2 fun z => U.ψ (u z))
    (p1byPull1 (U.Df u ξ)) Ξ₂ ∧ U.Df (p1kjGl01 (U.pc χ₂) u a.2) Ξ =
      p1byTwo (p1byCmp 0 (U.Df u ξ)) (p1byRot Ξ₂)) ↔ ∃ Ξ₂ : Form E2 sphere3,
        P1kwHat (U.pc χ₂) a.2 (p1cgW2 u) (p1byPull1 ξ) Ξ₂ ∧ Ξ = p1byTwo (p1byCmp 0 ξ) (p1byRot Ξ₂)
  rw [p1kyJ_W2, p1kyJ_pull1]
  constructor
  · rintro ⟨Ξ₂', k1, k2⟩
    obtain ⟨Ξ₂, rfl⟩ := U.Df_surj (Y := sphere3) (p1kjGl (U.pc χ₂) stdCutoff a.2 (p1cgW2 u)) Ξ₂'
    rw [p1kyJ_two01] at k2
    exact ⟨Ξ₂, (U.hat_iff χ₂ h₂ _ _ _).1 k1, (p1kyJ_Df_inj U _).1 k2⟩
  · rintro ⟨Ξ₂, k1, rfl⟩
    exact ⟨_, (U.hat_iff χ₂ h₂ _ _ _).2 k1, (p1kyJ_two01 U χ₂ u ξ a.2 Ξ₂).symm⟩

lemma p1kyJ_hat10 (h₁ : a.1 ∈ t4kΛ) (hm) (Ξ : Form E2 (p1kyNf10 T lab (U.pc χ₁) a hm).Y) :
    (p1kyNfJ10 J T lab χ₁ a hm).hat (fun z => U.ψ (u z)) (U.Df u ξ)
      (U.Df (p1kjGl10 (U.pc χ₁) u a.1) Ξ) ↔ (p1kyNf10 T lab (U.pc χ₁) a hm).hat u ξ Ξ := by
  change (∃ Ξ₁ : Form E2 sphere3, P1kwHatJ J χ₁ a.1 (p1cgW1 fun z => U.ψ (u z))
    (p1byPull0 (U.Df u ξ)) Ξ₁ ∧ U.Df (p1kjGl10 (U.pc χ₁) u a.1) Ξ =
      p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 (U.Df u ξ))) ↔ ∃ Ξ₁ : Form E2 sphere3,
        P1kwHat (U.pc χ₁) a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁ ∧
          Ξ = p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ)
  rw [p1kyJ_W1, p1kyJ_pull0]
  constructor
  · rintro ⟨Ξ₁', k1, k2⟩
    obtain ⟨Ξ₁, rfl⟩ := U.Df_surj (Y := sphere3) (p1kjGl (U.pc χ₁) stdCutoff a.1 (p1cgW1 u)) Ξ₁'
    rw [p1kyJ_two10] at k2
    exact ⟨Ξ₁, (U.hat_iff χ₁ h₁ _ _ _).1 k1, (p1kyJ_Df_inj U _).1 k2⟩
  · rintro ⟨Ξ₁, k1, rfl⟩
    exact ⟨_, (U.hat_iff χ₁ h₁ _ _ _).2 k1, (p1kyJ_two10 U χ₁ u ξ a.1 Ξ₁).symm⟩

lemma p1kyJ_hat11 (h₁ : a.1 ∈ t4kΛ) (h₂ : a.2 ∈ t4kΛ) (hm)
    (Ξ : Form E2 (p1kyNf11 T lab (U.pc χ₁) (U.pc χ₂) a hm).Y) :
    (p1kyNfJ11 J T lab χ₁ χ₂ a hm).hat (fun z => U.ψ (u z)) (U.Df u ξ)
      (U.Df (Y := (p1kyNf11 T lab (U.pc χ₁) (U.pc χ₂) a hm).Y)
        (p1kjGl11 (U.pc χ₁) (U.pc χ₂) u a.1 a.2) Ξ) ↔
      (p1kyNf11 T lab (U.pc χ₁) (U.pc χ₂) a hm).hat u ξ Ξ := by
  change (∃ Ξ₁ : Form E2 sphere3, P1kwHatJ J χ₁ a.1 (p1cgW1 fun z => U.ψ (u z))
    (p1byPull0 (U.Df u ξ)) Ξ₁ ∧ P1kwHatJ J χ₂ a.2 (p1kjGl10 χ₁ (fun z => U.ψ (u z)) a.1)
      (p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 (U.Df u ξ)))
      (U.Df (Y := sphere3) (p1kjGl (U.pc χ₂) stdCutoff a.2 (p1kjGl10 (U.pc χ₁) u a.1)) Ξ)) ↔
    ∃ Ξ₁ : Form E2 sphere3, P1kwHat (U.pc χ₁) a.1 (p1cgW1 u) (p1byPull0 ξ) Ξ₁ ∧
      P1kwHat (U.pc χ₂) a.2 (p1kjGl10 (U.pc χ₁) u a.1)
        (p1byTwo (zwPull (p1byS2 a.1) Ξ₁) (p1byCmp 2 ξ)) Ξ
  rw [p1kyJ_W1, p1kyJ_pull0, p1kyJ_gl10]
  constructor
  · rintro ⟨Ξ₁', k1, k2⟩
    obtain ⟨Ξ₁, rfl⟩ := U.Df_surj (Y := sphere3) (p1kjGl (U.pc χ₁) stdCutoff a.1 (p1cgW1 u)) Ξ₁'
    rw [p1kyJ_two10] at k2
    exact ⟨Ξ₁, (U.hat_iff χ₁ h₁ _ _ _).1 k1, (U.hat_iff χ₂ h₂ _ _ _).1 k2⟩
  · rintro ⟨Ξ₁, k1, k2⟩
    refine ⟨_, (U.hat_iff χ₁ h₁ _ _ _).2 k1, ?_⟩
    rw [p1kyJ_two10]
    exact (U.hat_iff χ₂ h₂ _ _ _).2 k2

end Glue

/-! ## 3. The forms of the bundle chart for `J` -/

section RpJ

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwGJ J) (T : P1hdTw chain3.X) (lab : Equiv.Perm (Fin 3))
  (χ₁ χ₂ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0) (S₁ S₂ : ℝ)

/-- **The forms of the memoir's bundle chart for `J` at a centre with two nodes**: the vector `w`
over `a = (a₁, a₂)` represents the form `Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` on the stable map `⊕_a V`, where
`u = ψ ∘ u₀`, the form `ξ = dψ ∘ ξ₀` along `u` has the fibre coordinate `w`, and the glueings are
those of the charts `χ₁`, `χ₂` at the nodal values, in the case of `a`. -/
structure P1kyRpJ (a : ℂ × ℂ) (V : chain3.X.S → S2) (w : (ntFib C) 0) {d : ℝ}
    (β : StableMap omS2 3 3 d) (ζ : Form E2 β.dom) : Prop where
  anti : ∀ y, ζ y ∈ β.dom.antiLinearForms J (β.u y) y
  ex : ∃ N, P1kyNaJ J T lab χ₁ χ₂ a N ∧ ∃ (F ξ : Form E2 chain3.X) (Ξ : Form E2 N.Y), P1kyFull F ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1 ∧
    P1kyXi C hσ h1 T (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ F ξ ∧
    N.hat (fun z => U.ψ (p1kyCen C T y₀ z)) (U.Df (p1kyCen C T y₀) ξ) Ξ ∧
      P1kwOutJ N.Y X (N.gl fun z => U.ψ (p1kyCen C T y₀ z)) (N.gl V) β Ξ ζ

/-- **The forms of the memoir's bundle chart for `J` are the forms `dψ ∘ ζ`** for the forms `ζ` of
the bundle chart for `jStd` with the pulled back data. -/
theorem p1kyRpJ_iff {a : ℂ × ℂ} (ha₁ : ‖a.1‖ < 1 / 2) (ha₂ : ‖a.2‖ < 1 / 2) (V : chain3.X.S → S2)
    (w : (ntFib C) 0) (α : StableMap omS2 3 3 p1zfd) (ζ : Form E2 α.dom) :
    P1kyRpJ U C hσ h1 X T lab χ₁ χ₂ y₀ S₁ S₂ a (fun z => U.ψ (V z)) w (p1hqPush U hJ α)
      (p1ksPost U hJ α ζ) ↔
      P1kyRp C hσ h1 (X.pull U) T lab (U.pc χ₁) (U.pc χ₂) y₀ S₁ S₂ a V w α ζ := by
  constructor
  · intro h
    refine ⟨fun y => (p1ksPost_anti U hJ α ζ y).1 (h.anti y), ?_⟩
    obtain ⟨N, hN, F, ξ, Ξ', m1, m2, m3, m4, m5⟩ := h.ex
    cases hN with
    | n00 h₁ h₂ =>
      obtain rfl : Ξ' = U.Df (p1kyCen C T y₀) ξ := m4
      exact ⟨_, .n00 h₁ h₂, F, ξ, ξ, m1, m2, m3, rfl,
        (p1kwOutJ_iff U hJ (chain3Dom lab) X _ V α ξ ζ).1 m5⟩
    | n01 h₁ h₂ hm =>
      obtain ⟨Ξ, rfl⟩ := U.Df_surj (Y := p1NDomM _ hm)
        (p1kjGl01 (U.pc χ₂) (p1kyCen C T y₀) a.2) Ξ'
      change P1kwOutJ (p1NDomM _ hm) X (p1kjGl01 χ₂ _ a.2) (p1kjGl01 χ₂ _ a.2) _ _ _ at m5
      rw [p1kyJ_gl01, p1kyJ_gl01] at m5
      exact ⟨_, .n01 h₁ h₂ hm, F, ξ, Ξ, m1, m2, m3,
        (p1kyJ_hat01 U χ₂ _ ξ T lab ⟨h₂, ha₂⟩ hm Ξ).1 m4,
        (p1kwOutJ_iff U hJ (p1NDomM _ hm) X _ _ α Ξ ζ).1 m5⟩
    | n10 h₁ h₂ hm =>
      obtain ⟨Ξ, rfl⟩ := U.Df_surj (Y := p1NDomM _ hm)
        (p1kjGl10 (U.pc χ₁) (p1kyCen C T y₀) a.1) Ξ'
      change P1kwOutJ (p1NDomM _ hm) X (p1kjGl10 χ₁ _ a.1) (p1kjGl10 χ₁ _ a.1) _ _ _ at m5
      rw [p1kyJ_gl10, p1kyJ_gl10] at m5
      exact ⟨_, .n10 h₁ h₂ hm, F, ξ, Ξ, m1, m2, m3,
        (p1kyJ_hat10 U χ₁ _ ξ T lab ⟨h₁, ha₁⟩ hm Ξ).1 m4,
        (p1kwOutJ_iff U hJ (p1NDomM _ hm) X _ _ α Ξ ζ).1 m5⟩
    | n11 h₁ h₂ hm =>
      obtain ⟨Ξ, rfl⟩ := U.Df_surj (Y := p1nmSph _ hm)
        (p1kjGl11 (U.pc χ₁) (U.pc χ₂) (p1kyCen C T y₀) a.1 a.2) Ξ'
      change P1kwOutJ (p1nmSph _ hm) X (p1kjGl11 χ₁ χ₂ _ a.1 a.2) (p1kjGl11 χ₁ χ₂ _ a.1 a.2) _ _ _ at m5
      rw [p1kyJ_gl11, p1kyJ_gl11] at m5
      exact ⟨_, .n11 h₁ h₂ hm, F, ξ, Ξ, m1, m2, m3,
        (p1kyJ_hat11 U χ₁ χ₂ _ ξ T lab ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩ hm Ξ).1 m4,
        (p1kwOutJ_iff U hJ (p1nmSph _ hm) X _ _ α Ξ ζ).1 m5⟩
  · intro h
    refine ⟨fun y => (p1ksPost_anti U hJ α ζ y).2 (h.anti y), ?_⟩
    obtain ⟨N, hN, F, ξ, Ξ, m1, m2, m3, m4, m5⟩ := h.ex
    cases hN with
    | n00 h₁ h₂ =>
      obtain rfl : Ξ = ξ := m4
      exact ⟨_, .n00 h₁ h₂, F, Ξ, U.Df (p1kyCen C T y₀) Ξ, m1, m2, m3, rfl,
        (p1kwOutJ_iff U hJ (chain3Dom lab) X _ V α Ξ ζ).2 m5⟩
    | n01 h₁ h₂ hm =>
      refine ⟨_, .n01 h₁ h₂ hm, F, ξ, U.Df (Y := p1NDomM _ hm) _ Ξ, m1, m2, m3,
        (p1kyJ_hat01 U χ₂ _ ξ T lab ⟨h₂, ha₂⟩ hm Ξ).2 m4, ?_⟩
      change P1kwOutJ (p1NDomM _ hm) X (p1kjGl01 χ₂ _ a.2) (p1kjGl01 χ₂ _ a.2) _ _ _
      rw [p1kyJ_gl01, p1kyJ_gl01]
      exact (p1kwOutJ_iff U hJ (p1NDomM _ hm) X _ _ α Ξ ζ).2 m5
    | n10 h₁ h₂ hm =>
      refine ⟨_, .n10 h₁ h₂ hm, F, ξ, U.Df (Y := p1NDomM _ hm) _ Ξ, m1, m2, m3,
        (p1kyJ_hat10 U χ₁ _ ξ T lab ⟨h₁, ha₁⟩ hm Ξ).2 m4, ?_⟩
      change P1kwOutJ (p1NDomM _ hm) X (p1kjGl10 χ₁ _ a.1) (p1kjGl10 χ₁ _ a.1) _ _ _
      rw [p1kyJ_gl10, p1kyJ_gl10]
      exact (p1kwOutJ_iff U hJ (p1NDomM _ hm) X _ _ α Ξ ζ).2 m5
    | n11 h₁ h₂ hm =>
      refine ⟨_, .n11 h₁ h₂ hm, F, ξ, U.Df (Y := p1nmSph _ hm) _ Ξ, m1, m2, m3,
        (p1kyJ_hat11 U χ₁ χ₂ _ ξ T lab ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩ hm Ξ).2 m4, ?_⟩
      change P1kwOutJ (p1nmSph _ hm) X (p1kjGl11 χ₁ χ₂ _ a.1 a.2) (p1kjGl11 χ₁ χ₂ _ a.1 a.2) _ _ _
      rw [p1kyJ_gl11, p1kyJ_gl11]
      exact (p1kwOutJ_iff U hJ (p1nmSph _ hm) X _ _ α Ξ ζ).2 m5

end RpJ

/-! ## 4. The centres -/

lemma p1kyJ_aff {L : LocalAddition E2 S2} {χ : OpenPartialHomeomorph S2 E2} (h : P1kjAff L χ) :
    P1kjAff (U.pullL L) (U.pc χ) := by
  obtain ⟨r, hr, ha⟩ := h
  refine ⟨r, hr, fun p hp h1 V hV => ?_⟩
  have e := U.pc_dp χ p V
  have k := ha (U.ψ p) ((U.pc_source χ p).1 hp) h1 (p1jcD U.ψ p V) (by
    rw [norm_tangentSpace_vectorSpace] at hV ⊢
    have k : ‖p1kwDp (U.pc χ) p V‖ < r := hV
    rw [e] at k; exact k)
  rw [← U.pullL_ex L] at k
  exact ⟨(U.pc_source χ _).2 k.1, k.2.trans (congrArg (χ (U.ψ p) + ·) e.symm)⟩

/-- **The centre `ψ ∘ u` with two nodes gives the centre `u`** with the pulled back data. -/
theorem P1jcUnif.cenC {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {χ₁ χ₂ : OpenPartialHomeomorph S2 E2}
    (h : P1kjCenC L (fun z => U.ψ (u z)) (fun z => (p1jcD U.ψ (u z)).comp (Θ z)) χ₁ χ₂) :
    P1kjCenC (U.pullL L) u Θ (U.pc χ₁) (U.pc χ₂) := by
  have hu : ∀ {v : S2 → S2}, ContMDiff 𝐈 𝐈 ∞ (fun y => U.ψ (v y)) → ContMDiff 𝐈 𝐈 ∞ v :=
    fun {v} k => (U.smooth_symm.comp k).congr fun y => (U.ψ.symm_apply_apply (v y)).symm
  have hf : ∀ {v b : S2 → S2} {A : S2 → E2 →L[ℝ] E2}, ContMDiff 𝐈 𝐈 ∞ (fun y => U.ψ (v y)) →
      ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun y => p1wiHat (b y) (U.ψ (v y)) ((p1jcD U.ψ (v y)).comp (A y))) →
      ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (v y) (A y) := by
    intro v b A k1 k2
    refine (((p1kw_hatD_smooth U.ψ.symm).comp k1).clm_comp k2).congr fun y => ?_
    refine Eq.trans ?_ (p1wiHat_comp (b y) (U.ψ (v y)) (U.ψ.symm (U.ψ (v y))) _ _)
    rw [U.ψ.symm_apply_apply]
    refine congrArg (p1wiHat (b y) (v y)) (ContinuousLinearMap.ext fun w => ?_)
    exact (U.D_symm (v y) (A y w)).symm
  exact {
    smooth := fun i => hu (h.smooth i)
    node₁ := U.ψ.injective h.node₁
    node₂ := U.ψ.injective h.node₂
    frame_main := hf (b := fun y => y) (h.smooth 0) h.frame_main
    frame_ghost := fun i hi => hf (b := fun _ => pt 2) (h.smooth i) (h.frame_ghost i hi)
    frame_inj := fun z v w k => h.frame_inj z (congrArg (p1jcD U.ψ (u z)) k)
    atlas₁ := U.pc_atlas h.atlas₁
    atlas₂ := U.pc_atlas h.atlas₂
    chart₁ := ⟨(U.pc_source χ₁ _).2 h.chart₁.1, h.chart₁.2⟩
    chart₂ := ⟨(U.pc_source χ₂ _).2 h.chart₂.1, h.chart₂.2⟩
    affine₁ := p1kyJ_aff U h.affine₁
    affine₂ := p1kyJ_aff U h.affine₂
    near_main := h.near_main.mono fun y k v => (U.pc_dp χ₁ _ _).trans (k v)
    near_mid₁ := h.near_mid₁.mono fun y k v => (U.pc_dp χ₁ _ _).trans (k v)
    near_mid₂ := h.near_mid₂.mono fun y k v => (U.pc_dp χ₂ _ _).trans (k v)
    near_end := h.near_end.mono fun y k v => (U.pc_dp χ₂ _ _).trans (k v) }

end GWMemoir
