import GWMemoir.P1Ky12
import GWMemoir.P1Kd5

/-!
# The memoir's bundle at a chain of three spheres: one point, and the coordinate change

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4, for two
nodes.

* `p1ky_own_out`, `p1ky_own_in`: the relation of the bundle over `W`, on the three spheres;
* **`P1kyTpt`**, **`p1kyTpt_of`**: the comparison of the memoir's bundle with the bundle over `W` at one
  point `(a₁, a₂, η)`, over all four types of `(a₁, a₂)`;
* `P1kyAmb`, **`p1ky_exists_amb`**: the coordinate change of the bases and the two families of fibre
  maps near a smooth centre with two nodes.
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

/-! ## 1. The relation of the bundle over `W` -/

section Own

variable {C : NTChart chain3 ntCentre3} {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {a : ℂ × ℂ} {d : ℝ} {α : StableMap omS2 3 3 d}
  {ζ : Form E2 α.dom} {w : (ntFib C) 0}

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable (ψ₁ ψ₂) in
/-- The four types in one form. -/
lemma p1ky_own_ex {η : Section E2 chain3.X} (h : P1kdOut C T τ a η w α ζ) :
    ∃ N, P1kyNa T τ ψ₁ ψ₂ a N ∧ ∃ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F ∧
      repC F w.1 ∧ P1hnOut N.Y N.c (N.G (p1byU η)) α (N.own (p1byU η) (p1bucL η F)) ζ := by
  by_cases h₁ : a.1 = 0
  · by_cases h₂ : a.2 = 0
    · obtain ⟨F, k1, k2⟩ := h.t00 h₁ h₂
      exact ⟨_, .n00 h₁ h₂, F, k1.1, k1.2, k2⟩
    · obtain ⟨hm, F, k1, k2⟩ := h.t01 h₁ h₂
      exact ⟨_, .n01 h₁ h₂ hm, F, k1.1, k1.2, k2⟩
  · by_cases h₂ : a.2 = 0
    · obtain ⟨hm, F, k1, k2⟩ := h.t10 h₁ h₂
      exact ⟨_, .n10 h₁ h₂ hm, F, k1.1, k1.2, k2⟩
    · obtain ⟨hm, F, k1, k2⟩ := h.t11 h₁ h₂
      exact ⟨_, .n11 h₁ h₂ hm, F, k1.1, k1.2, k2⟩

variable (ψ₁ ψ₂) in
/-- **The form represented by `w` in the bundle over `W`**, on the three spheres. -/
lemma p1ky_own_out (L : P1kyLg a) (x : (ntEuSc C) 0)
    (h : P1kdOut C T τ a (ntKEta C x) w α ζ) :
    ∃ F Ω : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F ∧ repC F w.1 ∧
      P1kyGl a (p1kyU C x) (p1kyL C x F) Ω ∧ P1kyRd T τ ψ₁ ψ₂ a (p1kyU C x) α ζ Ω := by
  obtain ⟨N, hN, F, k1, k2, k3⟩ := p1ky_own_ex ψ₁ ψ₂ h
  refine ⟨F, N.cp (N.own (p1kyU C x) (p1kyL C x F)), k1, k2,
    hN.gl_own L (p1kyU_srcB x) (p1kyU_srcC x) _, hN.cpt L _, N, hN, ?_⟩
  rw [hN.tc]
  exact k3

/-- **The converse.** -/
lemma p1ky_own_in (haut : ∀ g g' : α.Iso α, g = g') (L : P1kyLg a) (x : (ntEuSc C) 0)
    {F Ω : Form E2 chain3.X} (hr : repC F w.1) (hg : P1kyGl a (p1kyU C x) (p1kyL C x F) Ω)
    (h : P1kyRd T τ ψ₁ ψ₂ a (p1kyU C x) α ζ Ω) :
    P1kdInt C T τ a (ntKEta C x) w α ζ := by
  obtain ⟨N, hN, k⟩ := h.ex
  have e : N.tf Ω = N.own (p1kyU C x) (p1kyL C x F) := by
    have e1 : N.cp (N.own (p1kyU C x) (p1kyL C x F)) = Ω :=
      p1ky_eq_of L (hN.cpt L _) h.cpt ((hN.gl_own L (p1kyU_srcB x) (p1kyU_srcC x) _).eq hg)
    rw [← e1, hN.tc]
  rw [e] at k
  have k' := k.int haut
  cases hN with
  | n00 h₁ h₂ =>
    exact ⟨fun _ _ => ⟨F, hr, k'⟩, fun _ h' => absurd h₂ h', fun h' _ => absurd h₁ h',
      fun h' _ => absurd h₁ h'⟩
  | n01 h₁ h₂ hm =>
    exact ⟨fun _ h' => absurd h' h₂, fun _ _ => ⟨hm, F, hr, k'⟩, fun h' _ => absurd h₁ h',
      fun h' _ => absurd h₁ h'⟩
  | n10 h₁ h₂ hm =>
    exact ⟨fun h' _ => absurd h' h₁, fun h' _ => absurd h' h₁, fun _ _ => ⟨hm, F, hr, k'⟩,
      fun _ h' => absurd h₂ h'⟩
  | n11 h₁ h₂ hm =>
    exact ⟨fun h' _ => absurd h' h₁, fun h' _ => absurd h' h₁, fun _ h' => absurd h' h₂,
      fun _ _ => ⟨hm, F, hr, k'⟩⟩

end Own

/-! ## 2. One point -/

section Pt

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D) (X : P1kwG)
  (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0) (S₁ S₂ : ℝ)

/-- The points of the chart over `W`. -/
abbrev p1kyOO (C : NTChart chain3 ntCentre3) (D : P1hhDat) := p1hhO C isCutoff_stdCutoff D

/-- The relation of the memoir's bundle on an object of the chart over `W`. -/
abbrev p1kyRpC (V : chain3.X.S → S2) (y : p1kyOO C D) (w : (ntFib C) 0)
    (ζ : Form E2 (p1hhObj h y).dom) : Prop :=
  P1kyRp C hσ h1 X D.A D.lab ψ₁ ψ₂ y₀ S₁ S₂ y.1.1 V w (p1hhObj h y) ζ

/-- The projection of the fibre over `a = (a₁, a₂)`. -/
abbrev p1kyPj (C : NTChart chain3 ntCentre3) (a : ℂ × ℂ) : (ntFib C) 0 →L[ℝ] (ntFib C) 0 :=
  p1b3Rho C (p1ccrPar a) 0

/-- **The comparison at one point** of the chart: the memoir's bundle over `(a, V)` and the fibre of
the bundle over `W` at `y`. -/
structure P1kyTpt (V : chain3.X.S → S2) (y : p1kyOO C D)
    (U U' : (ntFib C) 0 →L[ℝ] (ntFib C) 0) : Prop where
  direct : ∀ (w : (ntFib C) 0) (v : p1hzL y) (ζ : Form E2 (p1hhObj h y).dom),
    p1kyRpC hσ h1 h X ψ₁ ψ₂ y₀ S₁ S₂ V y w ζ → p1hzRd y v = p1kyPj C y.1.1 (U w) →
      (p1hzAt F h y).Rep v ζ
  reverse : ∀ (v : p1hzL y) (ζ : Form E2 (p1hhObj h y).dom), (p1hzAt F h y).Rep v ζ →
    p1kyRpC hσ h1 h X ψ₁ ψ₂ y₀ S₁ S₂ V y (p1kyPj C y.1.1 (U' (p1hzRd y v))) ζ
  ex : ∀ w : (ntFib C) 0, ∃ ζ, p1kyRpC hσ h1 h X ψ₁ ψ₂ y₀ S₁ S₂ V y w ζ
  inj : ∀ (w w' : (ntFib C) 0) ζ, p1kyPj C y.1.1 w = w → p1kyPj C y.1.1 w' = w' →
    p1kyRpC hσ h1 h X ψ₁ ψ₂ y₀ S₁ S₂ V y w ζ → p1kyRpC hσ h1 h X ψ₁ ψ₂ y₀ S₁ S₂ V y w' ζ → w = w'

include F in
/-- The parameters of a point of the chart. -/
lemma p1ky_pa (y : p1kyOO C D) : P1kyPa C y.1.1 (p1ccrPar y.1.1) :=
  ⟨rfl, rfl, (p1hz_data F y).2.1, p1hz_half y⟩

variable {hσ h1 F h X ψ₁ ψ₂ y₀ S₁ S₂} {ε₁ ε₂ : ℝ} {f₁ f₁' f₂ f₂' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (D₁ : P1kwSt (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 D.A) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ f₁ f₁')
  (D₂ : P1kwSt (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 D.A) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ f₂ f₂')

variable (ψ₁ ψ₂) in
/-- The type of a point of the chart. -/
lemma p1ky_exists_na (y : p1kyOO C D) : ∃ N, P1kyNa D.A D.lab ψ₁ ψ₂ y.1.1 N := by
  by_cases h₁ : y.1.1.1 = 0
  · by_cases h₂ : y.1.1.2 = 0
    · exact ⟨_, .n00 h₁ h₂⟩
    · exact ⟨_, .n01 h₁ h₂ (p1kd4_adm01 y h₂)⟩
  · by_cases h₂ : y.1.1.2 = 0
    · exact ⟨_, .n10 h₁ h₂ (p1kd4_adm10 y h₁)⟩
    · exact ⟨_, .n11 h₁ h₂ (p1kd4_inj11 y h₁ h₂)⟩

include D₁ D₂ in
/-- **The comparison at one point**, from the statements of `GWMemoir.p1ky_maps`. -/
theorem p1kyTpt_of (y : p1kyOO C D) {x₁ : (ntEuSc C) 0} {V : chain3.X.S → S2}
    (Y : P1kyHy C hσ h1 X D.A D.lab ψ₁ ψ₂ y₀ S₁ S₂ ε₁ ε₂ y.1.1 x₁ y.1.2 V)
    {U U' : (ntFib C) 0 →L[ℝ] (ntFib C) 0}
    (k₁ : P1kyDirect C hσ h1 X D.A ψ₁ ψ₂ y₀ S₁ S₂ y.1.1 x₁ y.1.2 U)
    (k₂ : P1kyReverse C hσ h1 X D.A ψ₁ ψ₂ y₀ S₁ S₂ y.1.1 x₁ y.1.2 U') :
    P1kyTpt hσ h1 F h X ψ₁ ψ₂ y₀ S₁ S₂ V y U U' := by
  have haut : ∀ g g' : (p1hhObj h y).Iso (p1hhObj h y), g = g' :=
    fun g g' => (p1hh_aut h _ g).trans (p1hh_aut h _ g').symm
  have hp := p1ky_pa F y
  refine ⟨fun w v ζ hζ hv => ?_, fun v ζ hζ => ?_, fun w => ?_, fun w w' ζ e e' hζ hζ' => ?_⟩
  · obtain ⟨G, Q, Ω, m1, m2, m3, m4, m5, m6⟩ := hζ.mem D₁ D₂ Y
    obtain ⟨G', n1, n2⟩ := k₁ w G Q Ω m1 m2 m3 m5.cpt m4 m6
    exact p1kd4_in F h y (U w) v ζ hv hζ.anti (p1ky_own_in haut Y.lg y.1.2 n1 n2 m5)
  · obtain ⟨m1, m2⟩ := p1kd4_out F h y v ζ hζ
    obtain ⟨G, Ω, n1, n2, n3, n4⟩ := p1ky_own_out ψ₁ ψ₂ Y.lg y.1.2 m2
    obtain ⟨F₁, Q, o1, o2, o3, o4, o5⟩ := k₂ _ G Ω n1 n2 n4.cpt (n4.anti Y.lg y.1.2 m1) n3
    obtain ⟨N, hN, -⟩ := n4.ex
    obtain ⟨F₂, r1, r2, r3⟩ := p1ky_exists_proj (h1 := h1) hp Y.lg hN x₁ o1 o2 o4
    exact p1ky_rp_of D₁ D₂ Y m1 r1 r2 r3 n4 o5
  · obtain ⟨ζ₀, hζ₀⟩ := (p1hzAt F h y).ex 0
    obtain ⟨-, m2⟩ := p1kd4_out F h y 0 ζ₀ hζ₀
    obtain ⟨N, hN, -, -, -, φ, hφ, -⟩ := p1ky_own_ex ψ₁ ψ₂ m2
    exact p1ky_rp_exists D₁ D₂ Y w hN φ fun z => (hφ z).trans (Y.map N hN z)
  · exact P1kyRp.inj D₁ D₂ Y hp haut e e' hζ hζ'

end Pt

/-! ## 3. The coordinate change and the fibre maps -/

section Amb

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG) (L : LocalAddition E2 S2) (u : chain3.X.S → S2)
  (Θ : chain3.X.S → E2 →L[ℝ] E2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0)
  (S₁ S₂ : ℝ)

/-- **The data on the sc-Banach space**: `Φ` is the coordinate change `(a, η) ↦ (a, η')`, `x₁` the
section of the glued centre, `U`, `U'` the families of fibre maps over `(a, η)` and `(a, η')`. -/
structure P1kyAmb (D : P1hhDat) (ε₁ ε₂ : ℝ) (e : ℝ) (he : 0 < e)
    (Φ : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0)
    (x₁ : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0)
    (G G' : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0))
    (U U' : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0) : Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  fib : P1BvFib (V := ℂ × ℂ) (X := ntFib C) (Y := ntFib C) G U
  fib' : P1BvFib (V := ℂ × ℂ) (X := ntFib C) (Y := ntFib C) G' U'
  mem : ∀ q ∈ p1kyOO C (D.cut he he), q ∈ G
  mem' : ∀ q ∈ p1kyOO C (D.cut he he), Φ q ∈ G'
  maps : ∀ q ∈ p1kyOO C (D.cut he he), Φ q ∈ p1kyOO C D
  fst : ∀ q ∈ p1kyOO C (D.cut he he), (Φ q).1 = q.1
  same : ∀ q ∈ p1kyOO C (D.cut he he),
    P1kjcSameMap D.A L u Θ ψ₁ ψ₂ q.1 (ntocEta C q.2) (p1ccUx (Φ q).2)
  hy : ∀ q ∈ p1kyOO C (D.cut he he), P1kyHy C hσ h1 X D.A D.lab ψ₁ ψ₂ y₀ S₁ S₂ ε₁ ε₂ q.1 (x₁ q)
    (Φ q).2 (p1kjMC L u Θ (ntocEta C q.2))
  direct : ∀ q ∈ p1kyOO C (D.cut he he),
    P1kyDirect C hσ h1 X D.A ψ₁ ψ₂ y₀ S₁ S₂ q.1 (x₁ q) (Φ q).2 (U q)
  reverse : ∀ q ∈ p1kyOO C (D.cut he he),
    P1kyReverse C hσ h1 X D.A ψ₁ ψ₂ y₀ S₁ S₂ q.1 (x₁ q) (Φ q).2 (U' (Φ q))

variable {C hσ h1 X L u Θ ψ₁ ψ₂ y₀ S₁ S₂}

lemma p1ky_MC_zero : p1kjMC L u Θ 0 = u := funext fun z => by
  change L.ex ⟨u z, Θ z 0⟩ = u z
  rw [map_zero]; exact L.ex_zero _

/-- The points `(a, 0)`. -/
lemma p1ky_axis {D : P1hhDat} {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (h : ‖q.1‖ < ntSpA1 C)
    (h' : ‖q.1‖ < min D.s (p1cuRho C)) :
    ((q.1, 0) : (parDom (ℂ × ℂ) (ntEuSc C)) 0) ∈ p1kyOO C D :=
  (mem_p1kjcO isCutoff_stdCutoff).2 ⟨h, map_zero _, by
    change ‖(0 : (ntEuSc C) 0)‖ < D.r; rw [norm_zero]; exact D.pos, h'⟩

set_option maxHeartbeats 1000000 in
-- the coordinate change of the bases and both families of fibre maps are combined
/-- **The coordinate change and the fibre maps exist near a smooth centre with two nodes**, for all
twisted charts whose radius is at most a constant of `C`. -/
theorem p1ky_exists_amb (hL : C.L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) :
    ∃ r₀ > 0, ∀ {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
      {ψ₁ ψ₂ ψ₃ : OpenPartialHomeomorph S2 E2}, P1kjCenC L u Θ ψ₁ ψ₂ → ∀ {D : P1hhDat}, D.r ≤ r₀ →
      ∀ {y₀ : (ntEuSc C) 0}, ‖y₀‖ < D.r → y₀ ∈ (ntEuSc C).smooth →
      (∀ z, p1Mob (D.A.c z) (p1ccUx y₀ z) = u z) →
      ∀ {S₁ S₂ S₃ ε₁ ε₂ ε₃ : ℝ} {f₁ f₁' f₂ f₂' f₃ f₃' : E2 × E2 × ℝ → E2 →L[ℝ] E2},
      P1kyNod (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 D.A) ψ₁ (p1ccOA hσ 0 y₀) S₁
        ε₁ f₁ f₁' →
      P1kyNod (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 D.A) ψ₂ (p1ccPB h1 y₀) S₂
        ε₂ f₂ f₂' →
      P1kyNod (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) X (p1kyT3 D.A) ψ₃ (p1bucOC h1 0 y₀) S₃
        ε₃ f₃ f₃' →
      ∃ (e : ℝ) (he : 0 < e), e ≤ D.r ∧ ∃ Φ x₁ G G' U U',
        P1kyAmb C hσ h1 X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ D ε₁ ε₂ e he Φ x₁ G G' U U' := by
  obtain ⟨r₀, hr₀, H⟩ := p1kjc_two_amb hσ h1 hL hW
  refine ⟨r₀, hr₀, fun {L u Θ ψ₁ ψ₂ ψ₃} hC {D} hDr {y₀} hyr hys hu
    {S₁ S₂ S₃ ε₁ ε₂ ε₃ f₁ f₁' f₂ f₂' f₃ f₃'} D₁ D₂ D₃ => ?_⟩
  obtain ⟨e₀, he₀, H₀⟩ := H hC hDr hyr hu
  obtain ⟨V, V', Φ, G₀, hV, hF, -, -, hsub, hmap, -, -, -, hF0, hsame⟩ :=
    H₀ e₀ e₀ he₀ he₀ le_rfl le_rfl
  have hρc : 0 < p1cuRho C := p1cuRho_pos C
  have h00 : (((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)) : (parDom (ℂ × ℂ) (ntEuSc C)) 0) ∈ V :=
    hsub (p1ky_axis (D := D.cut he₀ he₀) (q := ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)))
      (by change ‖(0 : ℂ × ℂ)‖ < _; rw [norm_zero]; exact ntSpA1_pos C)
      (by change ‖(0 : ℂ × ℂ)‖ < _; rw [norm_zero]; exact lt_min he₀ hρc))
  have eU : p1kyCen C D.A y₀ = u := funext fun z => by
    change p1Mob _ (p1kyU C y₀ z) = _
    rw [show p1kyU C y₀ = p1ccUx y₀ from p1buc9_U y₀]; exact hu z
  obtain ⟨_, hnb₁⟩ := D₁.st.nb
  obtain ⟨_, hnb₂⟩ := D₂.st.nb
  obtain ⟨e₂, he₂, htg⟩ := p1ky_exists_tg hnb₁ hnb₂
  -- the map `s ↦ (s.1, 0)` and the points `x₁`
  set P₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0 := fun s => (s.1, 0) with hP₀
  have hd : ∀ {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}, IsOpen W →
      IsScDomain (parDom (ℂ × ℂ) (ntEuSc C)) W := fun h => p1nsi_isScDomain h
  have hP₀s : ∀ {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}, IsOpen W →
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := parDom (ℂ × ℂ) (ntEuSc C)) W P₀ := fun hW =>
    IsScSmooth.scPair (hd hW)
      ((ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) _).isScSmooth (hd hW))
      (isScSmooth_const_of_mem_smooth (hd hW) (Submodule.zero_mem _))
  have hP₀c : Continuous P₀ := continuous_fst.prodMk continuous_const
  set W₁ : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) := P₀ ⁻¹' V with hW₁
  have hW₁o : IsOpen W₁ := hV.preimage hP₀c
  set x₁ : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntEuSc C) 0 := fun s => (Φ (P₀ s)).2 with hx₁
  have hFsnd : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) V fun s => (Φ s).2 :=
    ((ScBanach.prodSndOp (ScBanach.const (ℂ × ℂ)) _).isScSmooth (hd isOpen_univ)).comp (hd hV)
      (hd isOpen_univ) hF (fun _ _ => mem_univ _)
  have hx₁s : ∀ {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}, IsOpen W → W ⊆ W₁ →
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W x₁ := fun hW hs =>
    IsScSmooth.comp (f := P₀) (g := fun s : (parDom (ℂ × ℂ) (ntEuSc C)) 0 => (Φ s).2)
      (hd hW) (hd hV) hFsnd (hP₀s hW) hs
  have hfst : ∀ {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}, IsOpen W → ∀ l : ℂ × ℂ →L[ℝ] ℂ,
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const ℂ) W fun s => l s.1 :=
    fun hW l => IsScSmooth.comp (hd hW) (isScDomain_univ _)
      ((ScOperator.ofConst l).isScSmooth (isScDomain_univ _))
      ((ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) _).isScSmooth (hd hW)) (mapsTo_univ _ _)
  have hsnd : ∀ {W : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}, IsOpen W →
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ntEuSc C) W fun s => s.2 := fun hW =>
    (ScBanach.prodSndOp (ScBanach.const (ℂ × ℂ)) _).isScSmooth (hd hW)
  have hbase : ∀ y : (ntEuSc C) 0, x₁ ((0 : ℂ × ℂ), y) = y₀ := fun y => congrArg Prod.snd hF0
  -- the two families of fibre maps
  have o₁ : IsOpen (V ∩ W₁) := hV.inter hW₁o
  obtain ⟨Ga, Ua, Ua', a1, a2, a3, a4, -, a6⟩ := p1ky_maps D₁ D₂ D₃ hys o₁
    (s₀ := ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0))) ⟨h00, h00⟩ (b := fun s => s.1)
    (hfst o₁ (ContinuousLinearMap.fst ℝ ℂ ℂ)) (hfst o₁ (ContinuousLinearMap.snd ℝ ℂ ℂ)) rfl
    (hx₁s o₁ inter_subset_right) (hFsnd.of_subset (hd o₁) inter_subset_left) (hbase 0) (hbase 0)
  obtain ⟨Gb, Ub', Ub, b1, b2, b3, -, b5, b6⟩ := p1ky_maps D₁ D₂ D₃ hys hW₁o
    (s₀ := ((0 : ℂ × ℂ), y₀)) h00 (b := fun s => s.1)
    (hfst hW₁o (ContinuousLinearMap.fst ℝ ℂ ℂ)) (hfst hW₁o (ContinuousLinearMap.snd ℝ ℂ ℂ)) rfl
    (hx₁s hW₁o subset_rfl) (hsnd hW₁o) (hbase y₀) rfl
  -- the radius
  have hFc : ContinuousOn Φ V := hF.isSc1.isSc0.continuousOn_base
  have oB : IsOpen (Ga ∩ (V ∩ Φ ⁻¹' Gb)) := a1.inter (hFc.isOpen_inter_preimage hV b1)
  obtain ⟨e₁, he₁, hbox⟩ := p1kjc_box oB
    ⟨a2, h00, by rw [mem_preimage, hF0]; exact b2⟩
  set e := min (min e₀ e₁) (min e₂ D.r) with hee
  have hepos : 0 < e := lt_min (lt_min he₀ he₁) (lt_min he₂ D.pos)
  have hl0 : e ≤ e₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hl1 : e ≤ e₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hl2 : e ≤ e₂ := (min_le_right _ _).trans (min_le_left _ _)
  -- the points
  have hm : ∀ q ∈ p1kyOO C (D.cut hepos hepos), ‖q.1‖ < ntSpA1 C ∧ ‖q.2‖ < e ∧ ‖q.1‖ < e ∧
      ‖q.1‖ < p1cuRho C := fun q hq => by
    obtain ⟨k1, -, k3, k4⟩ := (mem_p1kjcO isCutoff_stdCutoff).1 hq
    exact ⟨k1, k3, k4.trans_le (min_le_left _ _), k4.trans_le (min_le_right _ _)⟩
  have hcut : ∀ q ∈ p1kyOO C (D.cut hepos hepos), q ∈ p1kyOO C (D.cut he₀ he₀) := fun q hq => by
    obtain ⟨k1, k2, k3, k4⟩ := (mem_p1kjcO isCutoff_stdCutoff).1 hq
    exact (mem_p1kjcO isCutoff_stdCutoff).2 ⟨k1, k2, lt_of_lt_of_le k3 hl0,
      k4.trans_le (min_le_min_right _ hl0)⟩
  have hcut0 : ∀ q ∈ p1kyOO C (D.cut hepos hepos),
      ((q.1, 0) : (parDom (ℂ × ℂ) (ntEuSc C)) 0) ∈ p1kyOO C (D.cut he₀ he₀) := fun q hq =>
    p1ky_axis (hm q hq).1 (lt_min ((hm q hq).2.2.1.trans_le hl0) (hm q hq).2.2.2)
  have hin : ∀ q ∈ p1kyOO C (D.cut hepos hepos), q ∈ Ga ∩ (V ∩ Φ ⁻¹' Gb) := fun q hq =>
    hbox q ((hm q hq).2.2.1.trans_le hl1) ((hm q hq).2.1.trans_le hl1)
  -- the conditions on the parameters
  have hlg : ∀ q ∈ p1kyOO C (D.cut hepos hepos), P1kyLg q.1 ∧ P1kyTg D.A q.1 := fun q hq =>
    htg q.1 (((norm_fst_le q.1).trans_lt (hm q hq).2.2.1).trans_le hl2)
      (((norm_snd_le q.1).trans_lt (hm q hq).2.2.1).trans_le hl2)
  -- `x₁` gives the glued centre
  have hcen : ∀ q ∈ p1kyOO C (D.cut hepos hepos),
      P1kySm C D.A D.lab ψ₁ ψ₂ q.1 (p1kyCen C D.A y₀) (x₁ q) := fun q hq => by
    obtain ⟨-, m3⟩ := hsame _ (hcut0 q hq)
    have k := p1ky_sm_of (τ := D.lab) m3
    rw [show ntocEta C ((q.1, (0 : (ntEuSc C) 0)) : (parDom (ℂ × ℂ) (ntEuSc C)) 0).2 = 0 from
      p1cg_ntocEta_zero C, p1ky_MC_zero, ← eU] at k
    exact k
  have hx : ∀ q ∈ p1kyOO C (D.cut hepos hepos), P1kyCx C hσ h1 D.A ψ₁ ψ₂ y₀ q.1 (x₁ q) :=
    fun q hq => by
      obtain ⟨N, hN⟩ := p1ky_exists_na ψ₁ ψ₂ (⟨q, hq⟩ : p1kyOO C (D.cut hepos hepos))
      exact p1ky_cx_of (hlg q hq).1 (hlg q hq).2 hN (hcen q hq)
  have hfe : ∀ q ∈ p1kyOO C (D.cut hepos hepos), x₁ (Φ q) = x₁ q := fun q hq => by
    change (Φ ((Φ q).1, 0)).2 = (Φ (q.1, 0)).2
    rw [(hsame _ (hcut q hq)).1]
  have ha := fun q hq => a6 q (hin q hq).1 (hx q hq)
  have hb : ∀ q (hq : q ∈ p1kyOO C (D.cut hepos hepos)), _ := fun q hq => by
    have k := b6 _ (hin q hq).2.2
    rw [hfe q hq, (hsame _ (hcut q hq)).1] at k
    exact k (hx q hq)
  exact ⟨e, hepos, (min_le_right _ _).trans (min_le_right _ _), Φ, x₁, Ga, Gb, Ua, Ub,
    { isOpen := a1
      isOpen' := b1
      fib := a4
      fib' := b5
      mem := fun q hq => (hin q hq).1
      mem' := fun q hq => (hin q hq).2.2
      maps := fun q hq => (hmap _ (hcut q hq)).1
      fst := fun q hq => (hsame _ (hcut q hq)).1
      same := fun q hq => (hsame _ (hcut q hq)).2
      hy := fun q hq =>
        { lg := (hlg q hq).1
          cx := hx q hq
          tg := (hlg q hq).2
          g₁ := (ha q hq).1
          g₂ := (ha q hq).2.1
          g₃ := (ha q hq).2.2.1
          cen := hcen q hq
          map := p1ky_sm_of (hsame _ (hcut q hq)).2 }
      direct := fun q hq => (ha q hq).2.2.2.1
      reverse := fun q hq => (hb q hq).2.2.2.2 }⟩

end Amb

end GWMemoir
