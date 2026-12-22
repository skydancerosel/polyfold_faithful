import GWMemoir.P1TCa14
import GWMemoir.P1CCa22

/-!
# The transitions at the points with one node and two ghost spheres in one of the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps), Lemma 3.15 and Proposition 3.39.

* `p1tc1Gm`, **`p1tc1Gm_smooth`**: the chart map of an sc-smooth ambient map between two retracts;
* `P1tcNF.congr`: the normal form with equal data;
* **`p1tc1_amb_TC`**, **`p1tc1_amb_CT`**, **`p1tc1_amb_CC`**: for isomorphic objects over a point
  with one node, the ambient map `Q` near the point with the lift `P1tc1Lift` from which it comes:
  from a chart at `D₁₂₃` to a corner chart, from a corner chart to a chart at `D₁₂₃`, and between
  two corner charts at the points `a₁ = 0`, `a₂ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The chart map of an ambient map -/

section Retract

variable {E F : ScBanach} {O : Set (E 0)} {O' : Set (F 0)}

open Classical in
/-- **The chart map of an ambient map** `φ`: `q ↦ φ(q)` where `φ(q)` lies in the target set. -/
def p1tc1Gm (o' : O') (φ : E 0 → F 0) (q : ULift.{1} O) : ULift.{1} O' :=
  if h : φ q.down.1 ∈ O' then ULift.up ⟨_, h⟩ else ULift.up o'

lemma p1tc1Gm_val {o' : O'} {φ : E 0 → F 0} {q : ULift.{1} O} (h : φ q.down.1 ∈ O') :
    (p1tc1Gm o' φ q).down.1 = φ q.down.1 := by
  rw [p1tc1Gm, dif_pos h]

/-- **The chart map of an sc-smooth ambient map is sc-smooth.** -/
theorem p1tc1Gm_smooth {A : Set (E 0)} {A' : Set (F 0)} (hA : A = univ)
    (hO : IsScRetract E A O) (o₀ : O) (hO' : IsScRetract F A' O') (o₀' o' : O') {V : Set (E 0)}
    (hVo : IsOpen V) {φ : E 0 → F 0} (hφ : IsScSmooth V φ) (hV : ∀ x ∈ V, φ x ∈ O') :
    (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') (p1tc1Gm o' φ)
      {q : ULift.{1} O | q.down.1 ∈ V} := by
  subst hA
  have hc : Continuous fun q : ULift.{1} O => q.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen {q : ULift.{1} O | q.down.1 ∈ V} := hVo.preimage hc
  have hcont : ContinuousOn (p1tc1Gm (O := O) o' φ) {q : ULift.{1} O | q.down.1 ∈ V} := by
    have hind : Topology.IsInducing (fun z : ULift.{1} O' => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hφ 0).continuousOn_base.comp hc.continuousOn fun q hq => hq).congr fun q hq =>
      p1tc1Gm_val (hV _ hq)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun q hq => ?_
  set f := saURetractChart hO o₀
  set g := saURetractChart hO' o₀'
  have hf : (saUPolyR hO o₀).IsChart f := (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have hg : (saUPolyR hO' o₀').IsChart g := (saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)
  refine ⟨f, g, {q : ULift.{1} O | q.down.1 ∈ V}, hf, hg, hUo, hq, fun p hp => ⟨hp, trivial⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨R, hRe⟩ := id hO
  have himg : f '' {q : ULift.{1} O | q.down.1 ∈ V} = O ∩ V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.down.2, hp⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨ULift.up ⟨x, hx⟩, hxV, rfl⟩
  have hRr : (R.restrict hVo).retract = f '' {q : ULift.{1} O | q.down.1 ∈ V} := by
    rw [ScRetraction.restrict_retract, hRe, himg]
  refine (isScSmoothRetractMap_iff_exists ⟨R.restrict hVo, hRr⟩).2
    ⟨fun _ _ => (p1tc1Gm (O := O) o' φ _).down.2, R.restrict hVo, hRr, ?_⟩
  have hdom := (R.restrict hVo).isScDomain
  have hmem : ∀ x ∈ (R.restrict hVo).U, R.restrict hVo x ∈ O ∩ V := fun x hx => by
    rw [← himg, ← hRr]; exact mem_image_of_mem _ hx
  have h2 := hφ.comp hdom (p1nsi_isScDomain hVo) (R.restrict hVo).isScSmooth
    fun x hx => (hmem x hx).2
  refine IsScSmooth.congr hdom (fun x hx => ?_) h2
  obtain ⟨p, hp, hpx⟩ := himg.symm ▸ hmem x hx
  change φ (R.restrict hVo x) = (p1tc1Gm (O := O) o' φ (f.symm (R.restrict hVo x))).down.1
  rw [← hpx, f.symm_apply_apply (mem_univ p)]
  exact (p1tc1Gm_val (hV _ hp)).symm

end Retract

/-- The normal form with equal data. -/
lemma P1tcNF.congr {β : ℝ → ℝ} {c : p1Conf3} {a a' : ℂ} {v v' : twoSpheres.S → S2}
    {w w' : Fin 3 → ℂ} {d : ℝ} {α : StableMap omS2 3 3 d} (H : P1tcNF β c a v w α) (ha : a = a')
    (hv : v = v') (hw : w = w') : P1tcNF β c a' v' w' α := by
  subst ha hv hw; exact H

/-! ## 2. The ambient maps with values in a chart -/

section Data

/-- **The ambient map `Q = ((a₁′, a₂′), ξ′)` of a lift with values in a corner chart**, on `W`:
`a₁′ = P₁`, `c(a₂′) = K`, and the glued section of `ξ′` at the node of the two ghost spheres is
`X`. -/
structure P1tc1MapC (C : NTChart chain3 ntCentre3) (r' : ℝ)
    (q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0) {S : ScBanach} (s₀ : S 0) (V : Set (S 0))
    (P : S 0 → ℂ × P1tcW) (K : S 0 → ℂ) (X : S 0 → (p1ccE1 C) 0) (W : Set (S 0))
    (Q : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0) : Prop where
  isOpen : IsOpen W
  mem : s₀ ∈ W
  sub : W ⊆ V
  smooth : IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) W Q
  base : Q s₀ = q₀'
  mem_O : ∀ s ∈ W, Q s ∈ p1cuO C isCutoff_stdCutoff r'
  fst : ∀ s ∈ W, (Q s).1.1 = (P s).1
  snd_ne : ∀ s ∈ W, (Q s).1.2 ≠ 0
  cZ : ∀ s ∈ W, sdnl_cZ (Q s).1.2 = K s
  glue : ∀ s ∈ W, p1tcGs (Q s).1.2 (ntocEta C (Q s).2) = p1ccEt1 C (X s)

/-- **The ambient map `Q = (κ′ - κ₁, a′, η′)` of a lift with values in a chart at `D₁₂₃`**, on
`W`: `a′ = P₁`, `κ′ = K`, `η′ = X`. -/
structure P1tc1MapT (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (Λ₁ : Set ℂ) (κ₁ : ℂ)
    (r' ρ' : ℝ) (z₀' : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) {S : ScBanach} (s₀ : S 0)
    (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (K : S 0 → ℂ)
    (X : S 0 → (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0) (W : Set (S 0))
    (Q : S 0 → (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) : Prop where
  isOpen : IsOpen W
  mem : s₀ ∈ W
  sub : W ⊆ V
  smooth : IsScSmooth (F := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) W Q
  base : Q s₀ = z₀'
  mem_O : ∀ s ∈ W, Q s ∈ p1t1O C isCutoff_stdCutoff Λ₁ κ₁ r' ρ'
  fst : ∀ s ∈ W, (p1ttJ C hle (Q s)).1 = (P s).1
  kap : ∀ s ∈ W, κ₁ + (Q s).1.1 = K s
  sec : ∀ s ∈ W, (p1ttJ C hle (Q s)).2 = X s

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}

/-- **The ambient map with values in a corner chart identifies the objects.** -/
theorem P1tc1MapC.iso {C : NTChart chain3 ntCentre3} {hD : P1NDense hA C.δ C.h0 C.hmono}
    {hσD : P1NSigDisc (p1csA1 C)} {τ : Equiv.Perm (Fin 3)} {r' : ℝ} {c c' : p1Conf3}
    {N₂ : Set ((p1ccE1 C) 0)} {S : ScBanach} {a : S 0 → ℂ}
    {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {w : S 0 → Fin 3 → ℂ} {s₀ : S 0}
    {x₀' : (p1ccE1 C) 0} {e f : p1Conf3} {K₀ : ℂ} {V W : Set (S 0)} {P : S 0 → ℂ × P1tcW}
    {K : S 0 → ℂ} {X : S 0 → (p1ccE1 C) 0} {q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    {Q : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    (L : P1tc1Lift hA hD (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C) hσD
      isCutoff_stdCutoff (p1tcMC τ) c c' N₂ a x w s₀ x₀' e f K₀ V P K X)
    (M : P1tc1MapC C r' q₀' s₀ V P K X W Q) {s : S 0} (hs : s ∈ W) {d : ℝ}
    {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF stdCutoff c (a s) (p1NPre p1NLoc (p1NEta hA C.δ C.h0 C.hmono hD (x s))) (w s) α)
    (H' : P1tcNF stdCutoff c' (Q s).1.1 (p1NPre p1NLoc (p1tcGs (Q s).1.2 (ntocEta C (Q s).2)))
      (p1tcMC τ (nodeSa_c (Q s).1.2)) α') : Nonempty (α.Iso α') :=
  L.iso (M.sub hs) H (H'.congr (M.fst s hs) (congrArg (p1NPre p1NLoc) (M.glue s hs))
    (congrArg (p1tcMC τ) ((sdnl_cZ_eq (M.snd_ne s hs)).symm.trans (M.cZ s hs))))

/-- **The ambient map with values in a chart at `D₁₂₃` identifies the objects.** -/
theorem P1tc1MapT.iso {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C}
    {hD : P1NDense hA C.δ C.h0 C.hmono} {hσD : P1NSigDisc (ntA2 C)} {l κ₁ : ℂ} {Λ₁ : Set ℂ}
    {r' ρ' : ℝ} {c c' : p1Conf3}
    {N₂ : Set ((p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0)} {S : ScBanach}
    {a : S 0 → ℂ} {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {w : S 0 → Fin 3 → ℂ} {s₀ : S 0}
    {x₀' : (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0} {e f : p1Conf3}
    {K₀ : ℂ} {V W : Set (S 0)} {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ}
    {X : S 0 → (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0}
    {z₀' : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0}
    {Q : S 0 → (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0}
    (L : P1tc1Lift hA hD (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) hσD
      isCutoff_stdCutoff (p1tcMT l) c c' N₂ a x w s₀ x₀' e f K₀ V P K X)
    (M : P1tc1MapT C hle Λ₁ κ₁ r' ρ' z₀' s₀ V P K X W Q) {s : S 0} (hs : s ∈ W) {d : ℝ}
    {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF stdCutoff c (a s) (p1NPre p1NLoc (p1NEta hA C.δ C.h0 C.hmono hD (x s))) (w s) α)
    (H' : P1tcNF stdCutoff c' (p1ttJ C hle (Q s)).1
      (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
        (p1ttJ C hle (Q s)).2)) (p1tcMT l (κ₁ + (Q s).1.1)) α') : Nonempty (α.Iso α') :=
  L.iso (M.sub hs) H (H'.congr (M.fst s hs)
    (congrArg (fun y => p1NPre p1NLoc (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono
      (p1nb_dense C) y)) (M.sec s hs)) (congrArg (p1tcMT l) (M.kap s hs)))

end Data

/-! ## 3. The radii -/

/-- **`R` is a radius function for the sections of the charts at `D₁₂₃`.** -/
def P1tcRadT (C : NTChart sphTree2 ntCentre2) (R : p1Conf3 → ℝ) : Prop :=
  (∀ c, 0 < R c) ∧ ∀ c x, ‖x‖ < R c →
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) x (Sum.inl (pt 0)) = 0 →
      P1tcGood (p1nb_isStdNeck C) (p1nb_dense C) c x

/-- **`R` is a radius function for the glued sections of the corner charts.** -/
def P1tcRadC (C : NTChart chain3 ntCentre3) (R : p1Conf3 → ℝ) : Prop :=
  (∀ c, 0 < R c) ∧ ∀ c (ξ : (ntEuSc C) 0) (a : ℂ) (v : (p1ccE1 C) 0), ‖ξ‖ < R c →
    p1ccEt1 C v = p1tcGs a (ntocEta C ξ) → P1tcGood (p1csA1_isStdNeck C) (p1ccD1 C) c v

theorem p1tc1_exists_radT (C : NTChart sphTree2 ntCentre2) (h1 : ∀ j, (ntA2 C).s0 j = 1) :
    ∃ R, P1tcRadT C R := by
  choose R hR H using p1tc1_good_T (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) h1
  exact ⟨R, hR, H⟩

theorem p1tc1_exists_radC (C : NTChart chain3 ntCentre3)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (h1 : ∀ j, C.A.s0 j = 1) :
    ∃ R, P1tcRadC C R := by
  choose R hR H using p1tc1_good_C C hσ h1
  exact ⟨R, hR, H⟩

/-! ## 4. The three pairs of charts -/

section Amb

variable {κw Dw : ℝ}

/-- **Between two corner charts at a point with `a₁ = 0`, `a₂ ≠ 0`** (the corners may be
different). -/
theorem p1tc1_amb_CC {C : NTChart chain3 ntCentre3}
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
    (hδ : ∀ m, C.δ m < 2 * Real.pi) (hW : P1ndtWt C.δ κw Dw) {R : p1Conf3 → ℝ}
    (hR : P1tcRadC C R) (τ τ' : Equiv.Perm (Fin 3)) {c c' : p1Conf3} {r' : ℝ}
    {q₀ q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (h₁ : q₀.1.1 = 0) (h₂ : q₀.1.2 ∈ t4kΛ)
    (hq : ‖q₀.2‖ < R c) (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r') (h₂' : q₀'.1.2 ≠ 0)
    (hq' : ‖q₀'.2‖ < R c') {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF stdCutoff c q₀.1.1 (p1NPre p1NLoc (p1tcGs q₀.1.2 (ntocEta C q₀.2)))
      (p1tcMC τ (nodeSa_c q₀.1.2)) α)
    (H' : P1tcNF stdCutoff c' q₀'.1.1 (p1NPre p1NLoc (p1tcGs q₀'.1.2 (ntocEta C q₀'.2)))
      (p1tcMC τ' (nodeSa_c q₀'.1.2)) α') (hiso : Nonempty (α.Iso α')) :
    q₀'.1.1 = 0 ∧ ∃ x x₀' e f N₂ V P K X W Q,
      P1tc1Rel0 (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_isStdNeck C) (p1ccD1 C) c c' (x q₀) x₀'
        e f ∧
      p1ccEt1 C x₀' = p1tcGs q₀'.1.2 (ntocEta C q₀'.2) ∧
      P1tc1Lift (S := parDom (ℂ × ℂ) (ntEuSc C)) (p1csA1_isStdNeck C) (p1ccD1 C)
        (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C)
        (p1n_sigDisc_of_one (p1csA1_isStdNeck C) (p1cc_s0A1 hs1)) isCutoff_stdCutoff (p1tcMC τ')
        c c' N₂ (fun q => q.1.1) x (fun q => p1tcMC τ (sdnl_cZ q.1.2)) q₀ x₀' e f
        (sdnl_cZ q₀'.1.2) V P K X ∧
      P1tc1MapC C r' q₀' q₀ V P K X W Q ∧
      ∀ q ∈ V, q.1.2 ≠ 0 ∧ p1ccEt1 C (x q) = p1tcGs q.1.2 (ntocEta C q.2) := by
  obtain ⟨Us, x, hUo, hUq, ha, hx, hw, HU⟩ := p1tc1_src_C C hσ hs1 τ c (hR.2 c) h₂ hq
  obtain ⟨m1, -⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hq₀'
  have h₂Λ : q₀'.1.2 ∈ t4kΛ :=
    ⟨h₂', ntSpA1_half C (lt_of_le_of_lt (norm_snd_le q₀'.1) m1)⟩
  obtain ⟨B, -, haB, -, G, -, hG⟩ := p1tc1_exists_glue C hσ hs1 h₂Λ
  have hx₀' := hG (q₀'.1.2, q₀'.2) haB
  have e2 := (HU q₀ hUq).2.2
  obtain ⟨h₁', e, f, hrel, -, N₂, V, P, K, X, hV, L⟩ :=
    p1tc1_exists_lift (S := parDom (ℂ × ℂ) (ntEuSc C)) (p1csA1_isStdNeck C) (p1ccD1 C)
      (p1csA1_glueCharts C) (p1cc_s0A1 hs1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C)
      (p1n_sigDisc_of_one (p1csA1_isStdNeck C) (p1cc_s0A1 hs1)) (p1cc_s0A1 hs1) C.hδ0 hδ hW
      isCutoff_stdCutoff (p1tcMk_C τ') (c := c) (c' := c') hUo ha hx hw
      (fun s hs => (HU s hs).2.1.1) hUq h₁ (hR.2 c' _ _ _ hq' hx₀')
      ((congrFun hx₀' _).trans (p1cc_eta_sig hσ q₀'.2).1) (K₀ := sdnl_cZ q₀'.1.2)
      (fun h => h₂' (p1pm_cZ_eq_zero.1 h))
      (H.congr rfl (congrArg (p1NPre p1NLoc) e2.symm)
        (congrArg (p1tcMC τ) (sdnl_cZ_eq h₂.1).symm))
      (H'.congr rfl (congrArg (p1NPre p1NLoc) hx₀'.symm)
        (congrArg (p1tcMC τ') (sdnl_cZ_eq h₂').symm)) hiso
  obtain ⟨W, Q, w1, w2, w3, w4, w5, w6⟩ := p1tc1_tgt_C C hσ hs1 hL τ' hq₀' h₁' h₂' hx₀' L
  exact ⟨h₁', x, _, e, f, N₂, V, P, K, X, W, Q, hrel, hx₀', L,
    ⟨w1, w2, w3, w4, w5, fun s hs => (w6 s hs).1, fun s hs => (w6 s hs).2.1,
      fun s hs => (w6 s hs).2.2.1, fun s hs => (w6 s hs).2.2.2.1, fun s hs => (w6 s hs).2.2.2.2⟩,
    fun q hq => ⟨(HU q (hV hq)).1.1, (HU q (hV hq)).2.2⟩⟩

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} (hle : P1NBLe CT)
  (hE : P1TripObjE0 CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
  (hσ : ∃ e : (p1gCC C₀ CT).s = 2, (p1gCC C₀ CT).σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1) (hL : (p1gCC C₀ CT).L = p1NLoc)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) (hW : P1ndtWt CT.δ κw Dw) {R R' : p1Conf3 → ℝ}
  (hR : P1tcRadT CT R) (hR' : P1tcRadC (p1gCC C₀ CT) R') (τ : Equiv.Perm (Fin 3))
  {l κ₀ : ℂ} (hl : l ≠ 0)

include hE hT1 hσ hs1 hL hδ hW hR hR' hl in
/-- **From a chart at `D₁₂₃` to a corner chart**, at a point with `a = 0`. -/
theorem p1tc1_amb_TC {c c' : p1Conf3} {r' : ℝ}
    {q₀ : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)) 0}
    {q₀' : (parDom (ℂ × ℂ) (ntEuSc (p1gCC C₀ CT))) 0} (h₁ : (p1ttJ CT hle q₀).1 = 0)
    (hκ : κ₀ + q₀.1.1 ≠ 0) (hq : ‖(p1ttJ CT hle q₀).2‖ < R c)
    (hq₀' : q₀' ∈ p1cuO (p1gCC C₀ CT) isCutoff_stdCutoff r') (h₂' : q₀'.1.2 ≠ 0)
    (hq' : ‖q₀'.2‖ < R' c') {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF stdCutoff c (p1ttJ CT hle q₀).1 (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck CT) CT.δ
      CT.h0 CT.hmono (p1nb_dense CT) (p1ttJ CT hle q₀).2)) (p1tcMT l (κ₀ + q₀.1.1)) α)
    (H' : P1tcNF stdCutoff c' q₀'.1.1 (p1NPre p1NLoc (p1tcGs q₀'.1.2
      (ntocEta (p1gCC C₀ CT) q₀'.2))) (p1tcMC τ (nodeSa_c q₀'.1.2)) α')
    (hiso : Nonempty (α.Iso α')) :
    q₀'.1.1 = 0 ∧ ∃ x₀' e f N₂ V P K X W Q,
      P1tc1Rel0 (p1nb_isStdNeck CT) (p1nb_dense CT) (p1csA1_isStdNeck (p1gCC C₀ CT))
        (p1ccD1 (p1gCC C₀ CT)) c c' (p1ttJ CT hle q₀).2 x₀' e f ∧
      p1ccEt1 (p1gCC C₀ CT) x₀' = p1tcGs q₀'.1.2 (ntocEta (p1gCC C₀ CT) q₀'.2) ∧
      P1tc1Lift (S := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)) (p1nb_isStdNeck CT)
        (p1nb_dense CT) (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT))
        (p1csA1_glueCharts (p1gCC C₀ CT))
        (p1n_sigDisc_of_one (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1cc_s0A1 hs1)) isCutoff_stdCutoff
        (p1tcMC τ) c c' N₂ (fun z => (p1ttJ CT hle z).1) (fun z => (p1ttJ CT hle z).2)
        (fun z => p1tcMT l (κ₀ + z.1.1)) q₀ x₀' e f (sdnl_cZ q₀'.1.2) V P K X ∧
      P1tc1MapC (p1gCC C₀ CT) r' q₀' q₀ V P K X W Q := by
  obtain ⟨Us, hUo, hUq, ha, hx, hw, HU⟩ := p1tc1_src_T CT hle hl c (hR.2 c) hE hκ hq
  obtain ⟨m1, -⟩ := (p1cuO_mem_iff (p1gCC C₀ CT) isCutoff_stdCutoff).1 hq₀'
  have h₂Λ : q₀'.1.2 ∈ t4kΛ :=
    ⟨h₂', ntSpA1_half _ (lt_of_le_of_lt (norm_snd_le q₀'.1) m1)⟩
  obtain ⟨B, -, haB, -, G, -, hG⟩ := p1tc1_exists_glue (p1gCC C₀ CT) hσ hs1 h₂Λ
  have hx₀' := hG (q₀'.1.2, q₀'.2) haB
  obtain ⟨h₁', e, f, hrel, -, N₂, V, P, K, X, hV, L⟩ :=
    p1tc1_exists_lift (S := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)) (p1nb_isStdNeck CT)
      (p1nb_dense CT) (p1nb_glueCharts CT) hT1 (p1csA1_isStdNeck (p1gCC C₀ CT))
      (p1ccD1 (p1gCC C₀ CT)) (p1csA1_glueCharts (p1gCC C₀ CT))
      (p1n_sigDisc_of_one (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1cc_s0A1 hs1)) (p1cc_s0A1 hs1) CT.hδ0
      hδ hW isCutoff_stdCutoff (p1tcMk_C τ) (c := c) (c' := c') hUo ha hx hw
      (fun s hs => (HU s hs).1) hUq h₁ (hR'.2 c' _ _ _ hq' hx₀')
      ((congrFun hx₀' _).trans (p1cc_eta_sig hσ q₀'.2).1) (K₀ := sdnl_cZ q₀'.1.2)
      (fun h => h₂' (p1pm_cZ_eq_zero.1 h)) H
      (H'.congr rfl (congrArg (p1NPre p1NLoc) hx₀'.symm)
        (congrArg (p1tcMC τ) (sdnl_cZ_eq h₂').symm)) hiso
  obtain ⟨W, Q, w1, w2, w3, w4, w5, w6⟩ :=
    p1tc1_tgt_C (p1gCC C₀ CT) hσ hs1 hL τ hq₀' h₁' h₂' hx₀' L
  exact ⟨h₁', _, e, f, N₂, V, P, K, X, W, Q, hrel, hx₀', L,
    ⟨w1, w2, w3, w4, w5, fun s hs => (w6 s hs).1, fun s hs => (w6 s hs).2.1,
      fun s hs => (w6 s hs).2.2.1, fun s hs => (w6 s hs).2.2.2.1, fun s hs => (w6 s hs).2.2.2.2⟩⟩

include hE hT1 hσ hs1 hδ hW hR hR' hl in
/-- **From a corner chart to a chart at `D₁₂₃`**, at a point with `a₁ = 0`, `a₂ ≠ 0`. -/
theorem p1tc1_amb_CT (hEc : P1TripEc CT) {c c' : p1Conf3} {Λ₁ : Set ℂ} (hΛo : IsOpen Λ₁)
    {r' ρ' : ℝ} {q₀ : (parDom (ℂ × ℂ) (ntEuSc (p1gCC C₀ CT))) 0}
    {q₀' : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)) 0} (h₁ : q₀.1.1 = 0)
    (h₂ : q₀.1.2 ∈ t4kΛ) (hq : ‖q₀.2‖ < R' c)
    (hq₀' : q₀' ∈ p1t1O CT isCutoff_stdCutoff Λ₁ κ₀ r' ρ') (hκ : κ₀ + q₀'.1.1 ≠ 0)
    (hr' : ‖(p1ttJ CT hle q₀').2‖ < r') (hq' : ‖(p1ttJ CT hle q₀').2‖ < R c') {d : ℝ}
    {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF stdCutoff c q₀.1.1 (p1NPre p1NLoc (p1tcGs q₀.1.2
      (ntocEta (p1gCC C₀ CT) q₀.2))) (p1tcMC τ (nodeSa_c q₀.1.2)) α)
    (H' : P1tcNF stdCutoff c' (p1ttJ CT hle q₀').1 (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck CT) CT.δ
      CT.h0 CT.hmono (p1nb_dense CT) (p1ttJ CT hle q₀').2)) (p1tcMT l (κ₀ + q₀'.1.1)) α')
    (hiso : Nonempty (α.Iso α')) :
    (p1ttJ CT hle q₀').1 = 0 ∧ ∃ x e f N₂ V P K X W Q,
      P1tc1Rel0 (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT)) (p1nb_isStdNeck CT)
        (p1nb_dense CT) c c' (x q₀) (p1ttJ CT hle q₀').2 e f ∧
      P1tc1Lift (S := parDom (ℂ × ℂ) (ntEuSc (p1gCC C₀ CT))) (p1csA1_isStdNeck (p1gCC C₀ CT))
        (p1ccD1 (p1gCC C₀ CT)) (p1nb_isStdNeck CT) (p1nb_dense CT) (p1nb_glueCharts CT)
        (p1nb_sigDisc CT) isCutoff_stdCutoff
        (p1tcMT l) c c' N₂ (fun q => q.1.1) x (fun q => p1tcMC τ (sdnl_cZ q.1.2)) q₀
        (p1ttJ CT hle q₀').2 e f (κ₀ + q₀'.1.1) V P K X ∧
      P1tc1MapT CT hle Λ₁ κ₀ r' ρ' q₀' q₀ V P K X W Q ∧
      ∀ q ∈ V, q.1.2 ≠ 0 ∧
        p1ccEt1 (p1gCC C₀ CT) (x q) = p1tcGs q.1.2 (ntocEta (p1gCC C₀ CT) q.2) := by
  obtain ⟨Us, x, hUo, hUq, ha, hx, hw, HU⟩ :=
    p1tc1_src_C (p1gCC C₀ CT) hσ hs1 τ c (hR'.2 c) h₂ hq
  have e2 := (HU q₀ hUq).2.2
  have hη := p1to_eta_zero CT hle hE q₀'.2
  obtain ⟨h₁', e, f, hrel, -, N₂, V, P, K, X, hV, L⟩ :=
    p1tc1_exists_lift (S := parDom (ℂ × ℂ) (ntEuSc (p1gCC C₀ CT)))
      (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT)) (p1csA1_glueCharts (p1gCC C₀ CT))
      (p1cc_s0A1 hs1) (p1nb_isStdNeck CT) (p1nb_dense CT) (p1nb_glueCharts CT) (p1nb_sigDisc CT)
      hT1 CT.hδ0 hδ hW isCutoff_stdCutoff (p1tcMk_T hl) (c := c) (c' := c') hUo ha hx hw
      (fun s hs => (HU s hs).2.1.1) hUq h₁ (x₀' := (p1ttJ CT hle q₀').2) (hR.2 c' _ hq' hη) hη
      (K₀ := κ₀ + q₀'.1.1) hκ
      (H.congr rfl (congrArg (p1NPre p1NLoc) e2.symm)
        (congrArg (p1tcMC τ) (sdnl_cZ_eq h₂.1).symm)) H' hiso
  obtain ⟨W, Q, w1, w2, w3, w4, w5, w6⟩ := p1tc1_tgt_T CT hle hEc hΛo hq₀' hr' h₁' rfl L
  exact ⟨h₁', x, e, f, N₂, V, P, K, X, W, Q, hrel, L,
    ⟨w1, w2, w3, w4, w5, fun s hs => (w6 s hs).1, fun s hs => (w6 s hs).2.1,
      fun s hs => (w6 s hs).2.2.1, fun s hs => (w6 s hs).2.2.2⟩,
    fun q hq => ⟨(HU q (hV hq)).1.1, (HU q (hV hq)).2.2⟩⟩

end Amb

end GWMemoir
