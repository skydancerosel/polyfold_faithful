import GWMemoir.P1BunX12

/-!
# The change of the domain and of the target on a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).  A family of pairs `(D, C)` of
diffeomorphisms of `S²` compatible with the gluing identifications is given on the necks by maps
`Ψ⁺`, `Ψ⁻` of the cylinder at bounded distance from the identity.

* `P1bxNeck`: the data on the necks;
* `P1bxNeck.regP`, `P1bxNeck.regM`: a point of the target neck and its image;
* `p1bxGaP`, `p1bxGaM`: the forms `Γ(gE^±) dg ∘ W^±(D ·) ∘ dD`;
* `p1bx13_GaP_at`, `p1bx13_GaM_at`: they are anti-linear for `J₀`;
* `p1bx13_modify`: a form may be changed at the nodal points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The data on the necks -/

section Data

variable {Q P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **A family of domain maps on the necks**: over `q ∈ G`, `a = aS q` is the gluing parameter of
the source of the fibre map, `a' = aT q` that of its target, `D : S² → S²` the map of the first
sphere and `C` the map of the second sphere, both from the target to the source. -/
structure P1bxNeck (G : Set Q) (κ : Q → P) (aS aT : Q → ℂ) (D C : Q → S2D) (B : Set P) (N : ℕ)
    (h₁ : ℝ) (Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  one_le : 1 ≤ h₁
  maps : MapsTo κ G B
  mapP : c51_MapHyp B Ψp
  mapM : c51_MapHyp B Ψm
  dispP : ∀ p ∈ B, ∀ x, |(Ψp (p, x)).1 - x.1| ≤ N
  dispM : ∀ p ∈ B, ∀ x, |(Ψm (p, x)).1 - x.1| ≤ N
  lt_half : ∀ q ∈ G, ‖aS q‖ < 1 / 2
  lt_half' : ∀ q ∈ G, ‖aT q‖ < 1 / 2
  zero_iff : ∀ q ∈ G, aT q = 0 ↔ aS q = 0
  len : ∀ q ∈ G, aS q ≠ 0 → |glLength (aS q) - (glLength (aT q) - 2 * h₁)| ≤ 2 * N
  main : ∀ q ∈ G, ∀ s t : ℝ, 0 < s → (aS q = 0 ∨ (s < glLength (aT q) - 2 * h₁ ∧
      s < (glLength (aT q) - 2 * h₁) / 2 + 1)) →
    D q (zyPS (s + h₁ + 1, t)) =
      zyPS ((Ψp (κ q, (s, t))).1 + 1, (Ψp (κ q, (s, t))).2)
  ghost : ∀ q ∈ G, ∀ s t : ℝ, s < 0 → (aS q = 0 ∨ (-(glLength (aT q) - 2 * h₁) < s ∧
      -((glLength (aT q) - 2 * h₁) / 2 + 1) < s)) →
    C q (zyPS (h₁ - s + 1, -t)) =
      zyPS (1 - (Ψm (κ q, (s, t))).1, -(Ψm (κ q, (s, t))).2)

/-- The part of the first sphere used by the target. -/
def p1bxWp (b : ℂ) : Set S2 := {z | b = 0 ∨ zyB b z ≠ 0}

/-- The part of the second sphere used by the target. -/
def p1bxWm (b : ℂ) : Set S2 := {w | b = 0 ∨ zyB b (t4kI b w) ≠ 1}

variable {G : Set Q} {κ : Q → P} {aS aT : Q → ℂ} {D C : Q → S2D} {B : Set P} {N : ℕ}
    {h₁ : ℝ} {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ}

/-- **A point of the first neck of the target and its image.** -/
theorem P1bxNeck.regP (H : P1bxNeck G κ aS aT D C B N h₁ Ψp Ψm) {q : Q} (hq : q ∈ G) {S₀ S : ℝ}
    (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)
    (hbig : aS q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (aS q)) {x : ℝ × ℝ} (hx : S < x.1 + h₁ + 1)
    (hW : zyPS (x.1 + h₁ + 1, x.2) ∈ p1bxWp (aT q)) :
    S₀ ≤ (Ψp (κ q, x)).1 ∧ (aS q = 0 ∨ ((Ψp (κ q, x)).1 ≤ glLength (aS q) / 2 + (2 * N + 1 : ℕ) ∧
      (Ψp (κ q, x)).1 ≤ glLength (aS q) - S₀)) ∧
      ∀ᶠ s in 𝓝 x.1, D q (zyPS (s + h₁ + 1, x.2)) =
        zyPS ((Ψp (κ q, (s, x.2))).1 + 1, (Ψp (κ q, (s, x.2))).2) := by
  have hd := abs_le.1 (H.dispP _ (H.maps hq) x)
  have h1 := H.one_le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hx0 : 0 < x.1 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · by_cases h0 : aS q = 0
    · exact Or.inl h0
    · right
      have h0' : aT q ≠ 0 := fun h => h0 ((H.zero_iff q hq).1 h)
      have h2 := hW.resolve_left h0'
      have hlt : x.1 + h₁ - glLength (aT q) / 2 < 1 := by
        by_contra hc
        refine h2 ?_
        rw [zyB_PS]
        exact isCutoff_stdCutoff.zero_of_ge (not_lt.1 hc)
      have hl := abs_le.1 (H.len q hq h0)
      have hb := hbig h0
      push_cast
      constructor <;> linarith
  · have key : ∀ᶠ s in 𝓝 x.1, 0 < s ∧ (aS q = 0 ∨ (s < glLength (aT q) - 2 * h₁ ∧
        s < (glLength (aT q) - 2 * h₁) / 2 + 1)) := by
      refine (lt_mem_nhds hx0).and ?_
      by_cases h0 : aS q = 0
      · exact Eventually.of_forall fun s => Or.inl h0
      · have h0' : aT q ≠ 0 := fun h => h0 ((H.zero_iff q hq).1 h)
        have h2 := hW.resolve_left h0'
        have hlt : x.1 + h₁ - glLength (aT q) / 2 < 1 := by
          by_contra hc
          refine h2 ?_
          rw [zyB_PS]
          exact isCutoff_stdCutoff.zero_of_ge (not_lt.1 hc)
        have hl := abs_le.1 (H.len q hq h0)
        have hb := hbig h0
        filter_upwards [gt_mem_nhds (show x.1 < glLength (aT q) - 2 * h₁ by linarith),
          gt_mem_nhds (show x.1 < (glLength (aT q) - 2 * h₁) / 2 + 1 by linarith)] with s e1 e2
        exact Or.inr ⟨e1, e2⟩
    filter_upwards [key] with s hs
    exact H.main q hq s x.2 hs.1 hs.2

/-- **A point of the second neck of the target and its image.** -/
theorem P1bxNeck.regM (H : P1bxNeck G κ aS aT D C B N h₁ Ψp Ψm) {q : Q} (hq : q ∈ G) {S₀ S : ℝ}
    (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)
    (hbig : aS q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (aS q)) {x : ℝ × ℝ} (hx : S < h₁ - x.1 + 1)
    (hW : zyPS (h₁ - x.1 + 1, -x.2) ∈ p1bxWm (aT q)) :
    (Ψm (κ q, x)).1 ≤ -S₀ ∧ (aS q = 0 ∨
      (-(glLength (aS q) / 2 + (2 * N + 1 : ℕ)) ≤ (Ψm (κ q, x)).1 ∧
      S₀ - glLength (aS q) ≤ (Ψm (κ q, x)).1)) ∧
      ∀ᶠ s in 𝓝 x.1, C q (zyPS (h₁ - s + 1, -x.2)) =
        zyPS (1 - (Ψm (κ q, (s, x.2))).1, -(Ψm (κ q, (s, x.2))).2) := by
  have hd := abs_le.1 (H.dispM _ (H.maps hq) x)
  have h1 := H.one_le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hx0 : x.1 < 0 := by linarith
  have hlow : aS q ≠ 0 → -((glLength (aT q) - 2 * h₁) / 2 + 1) < x.1 := fun h0 => by
    have h0' : aT q ≠ 0 := fun h => h0 ((H.zero_iff q hq).1 h)
    have h2 := hW.resolve_left h0'
    by_contra hc
    refine h2 ?_
    rw [zyI_PS (p1bx11_mem (H.lt_half' q hq) h0'),
      show glLength (aT q) + 2 - (h₁ - x.1 + 1, -x.2).1 = (glLength (aT q) - h₁ + x.1) + 1 by
        change glLength (aT q) + 2 - (h₁ - x.1 + 1) = _; ring, zyB_PS]
    refine isCutoff_stdCutoff.one_of_le _ ?_
    linarith [not_lt.1 hc]
  refine ⟨by linarith, ?_, ?_⟩
  · by_cases h0 : aS q = 0
    · exact Or.inl h0
    · right
      have hlt := hlow h0
      have hl := abs_le.1 (H.len q hq h0)
      have hb := hbig h0
      push_cast
      constructor <;> linarith
  · have key : ∀ᶠ s in 𝓝 x.1, s < 0 ∧ (aS q = 0 ∨ (-(glLength (aT q) - 2 * h₁) < s ∧
        -((glLength (aT q) - 2 * h₁) / 2 + 1) < s)) := by
      refine (gt_mem_nhds hx0).and ?_
      by_cases h0 : aS q = 0
      · exact Eventually.of_forall fun s => Or.inl h0
      · have hlt := hlow h0
        have hl := abs_le.1 (H.len q hq h0)
        have hb := hbig h0
        filter_upwards [lt_mem_nhds (show -(glLength (aT q) - 2 * h₁) < x.1 by linarith),
          lt_mem_nhds hlt] with s e1 e2
        exact Or.inr ⟨e1, e2⟩
    filter_upwards [key] with s hs
    exact H.ghost q hq s x.2 hs.1 hs.2

end Data

/-! ## 2. The forms on the target -/

section Forms

variable (g : HolAutS2) (D : S2D) (b : ℂ) (η : Section E2 twoSpheres) (F : Form E2 twoSpheres)

/-- **`dg` applied to `W⁺`**, pulled back by `D`. -/
def p1bxOmP : Form E2 sphere3 := fun z =>
  (g.d (p1bxMP b η (D z))).comp (zwPull D (p1bxWP b η F) z)

/-- `dg` applied to `W⁻`, pulled back by `D`. -/
def p1bxOmM : Form E2 sphere3 := fun w =>
  (g.d (p1bxMM b η (D w))).comp (zwPull D (p1bxWM b η F) w)

/-- **The form `Γ(g E⁺) dg W⁺`** in the chart at `e₂`. -/
def p1bxGaP : Form E2 sphere3 := fun z =>
  (tangentCoordChange 𝓘(ℝ, E2) (g.φ (p1bxMP b η (D z))) (pt 2 : S2) (g.φ (p1bxMP b η (D z)))).comp
    (p1bxOmP g D b η F z)

/-- The form `Γ(g E⁻) dg W⁻` in the chart at `e₂`. -/
def p1bxGaM : Form E2 sphere3 := fun w =>
  (tangentCoordChange 𝓘(ℝ, E2) (g.φ (p1bxMM b η (D w))) (pt 2 : S2) (g.φ (p1bxMM b η (D w)))).comp
    (p1bxOmM g D b η F w)

/-- `J₀` and the coordinate change from `e₂`. -/
lemma p1bx13_tcc_J {q : S2} (hq : q ∈ (φp).source) (v : E2) :
    jStdMap q (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q v) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q (p1ncJ0 v) := by
  have h := p1nc_tcc_j hq (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q v)
  rw [s2_tcc_inv' _ _ hq] at h
  rw [← h, s2_tcc_inv _ _ hq]

variable {b F}

lemma p1bx13_at_iff {ζ : Form E2 sphere3} {z : S2} :
    ζ z ∈ sphere3.antiLinearForms p1bvJ0 (0 : E2) z ↔ P1bxAt ζ z :=
  NodalSurface.mem_antiLinearForms _ _

/-- **The glued form is anti-linear for `J₀`.** -/
theorem p1bx13_glu_at (hb : b ∈ t4kΛ) {ν : Form E2 twoSpheres}
    (hν : IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν) (y : S2) :
    P1bxAt (p1bu1Glu b ν) y := by
  refine p1bx13_at_iff.1 ?_
  change zyB b y • zyP ν y + (1 - zyB b y) • zyQ b ν y ∈ _
  refine Submodule.add_mem _ ?_ ?_
  · by_cases h : y = pt 2
    · have h0 : zyB b y = 0 := by rw [h]; exact t4kG_pt2 _
      rw [h0, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (zy_anti_P p1bvJ0 (0 : E2) hν h)
  · by_cases h : y = -pt 2
    · have h0 : zyB b y = 1 := by rw [h]; exact t4kG_neg _
      rw [h0, sub_self, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (zy_anti_Q p1bvJ0 (0 : E2) hν fun h' => h ?_)
      rw [← t4kI_invol hb y, h', t4kI_pt2 hb]

theorem p1bx13_LP_at (hb : ‖b‖ < 1 / 2) {ν : Form E2 twoSpheres}
    (hν : IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν) {y : S2} (hy : y ≠ pt 2) :
    P1bxAt (p1bxLP b ν) y := by
  by_cases h : b = 0
  · rw [p1bxLP, if_pos h]
    exact p1bx13_at_iff.1 (zy_anti_P p1bvJ0 (0 : E2) hν hy)
  · rw [p1bxLP, if_neg h]
    exact p1bx13_glu_at (p1bx11_mem hb h) hν y

theorem p1bx13_LM_at (hb : ‖b‖ < 1 / 2) {ν : Form E2 twoSpheres}
    (hν : IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν) {y : S2} (hy : y ≠ pt 2) :
    P1bxAt (p1bxLM b ν) y := by
  by_cases h : b = 0
  · rw [p1bxLM, if_pos h]
    exact p1bx13_at_iff.1 ((zy_anti_side p1bvJ0 (0 : E2) false _ _).1
      (hν _ (zx_off_nodes (b := false) hy)))
  · rw [p1bxLM, if_neg h]
    exact p1bx13_at_iff.1 (zy_anti_pull p1bvJ0 (0 : E2) (t4kI b)
      (fun x => zr_t4kN_holo _ _ _ _ b x) (p1bx13_at_iff.2
        (p1bx13_glu_at (p1bx11_mem hb h) hν _)))

/-- The composition is anti-linear for `J₀`. -/
lemma p1bx13_at_aux {q : S2} (hq : q ∈ (φp).source) (hgq : g.φ q ∈ (φp).source) {y : S2}
    {L W : E2 →L[ℝ] E2} (hL : ∀ v, p1ncJ0 (L v) = -(L (jStdMap y v)))
    (hW : W = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q).comp L) {n n' : E2}
    (hn : n' = jStdMap y n) :
    p1ncJ0 (tangentCoordChange 𝓘(ℝ, E2) (g.φ q) (pt 2 : S2) (g.φ q) (g.d q (W n))) =
      -(tangentCoordChange 𝓘(ℝ, E2) (g.φ q) (pt 2 : S2) (g.φ q) (g.d q (W n'))) := by
  have e2 : ∀ u : E2, W u = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q (L u) := fun u => by
    rw [hW]; rfl
  have e3 : jStdMap (g.φ q) (g.d q (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q (L n))) =
      g.d q (jStdMap q (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q (L n))) :=
    g.holo q (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) q q (L n))
  rw [e2, e2, hn, ← p1nc_tcc_j hgq, e3, p1bx13_tcc_J hq, hL, map_neg, map_neg, map_neg]

variable {g D}

theorem p1bx13_GaP_at (hb : ‖b‖ < 1 / 2)
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    (hD : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y).comp (jStdMap y) =
      (jStdMap (D y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y)) {z : S2}
    (hq : p1bxMP b η (D z) ∈ (φp).source) (hgq : g.φ (p1bxMP b η (D z)) ∈ (φp).source)
    (hy : D z ≠ pt 2) (hc : p1bu1Chi (D z) = 1) : P1bxAt (p1bxGaP g D b η F) z :=
  fun v => p1bx13_at_aux g hq hgq (p1bx13_LP_at hb (p1bvQf_anti hF) hy) (p1bx11_WP_near η hb hc F)
    (congrArg (fun T : E2 →L[ℝ] E2 => T v) (hD z))

theorem p1bx13_GaM_at (hb : ‖b‖ < 1 / 2)
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    (hD : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y).comp (jStdMap y) =
      (jStdMap (D y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y)) {w : S2}
    (hq : p1bxMM b η (D w) ∈ (φp).source) (hgq : g.φ (p1bxMM b η (D w)) ∈ (φp).source)
    (hy : D w ≠ pt 2) (hc : b = 0 ∨ p1bu1Chi (t4kI b (D w)) = 1) :
    P1bxAt (p1bxGaM g D b η F) w :=
  fun v => p1bx13_at_aux g hq hgq (p1bx13_LM_at hb (p1bvQf_anti hF) hy) (p1bx11_WM_near η hb hc F)
    (congrArg (fun T : E2 →L[ℝ] E2 => T v) (hD w))

end Forms

/-! ## 3. Values at the nodal points -/

section Modify

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {S : ℝ}

include hA in
/-- **The representatives do not see the nodal points**, where the closed discs lie below them. -/
theorem p1bx13_modify (hS : P1bx9Disc A S) {ν ν' : Form E2 twoSpheres}
    {v : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ν v)
    (hl : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inl z) = ν (Sum.inl z))
    (hr' : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inr z) = ν (Sum.inr z)) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ν' v := by
  have hne : ∀ y : S2, p1nsHt y < p1nnHs S → y ≠ pt 2 := fun y hy h => by
    rw [h, p1nsHt_pt2] at hy; exact lt_asymm hy (p1nnHs_lt_one S)
  have key : ∀ (z : S2) (ε : ℝ) (d : Fin 2) (k : NN) (ζ ζ' : Form E2 sphere3),
      (∀ p ∈ closedDisc, ζ (p1nsDp z ε p) = ζ' (p1nsDp z ε p)) → ∀ p,
      p1bvsD z ε d k ζ p = p1bvsD z ε d k ζ' p := fun z ε d k ζ ζ' h p => by
    by_cases hp : p ∈ closedDisc
    · rw [p1bvsD, p1bvsD, h p hp]
    · have h0 : discCut p = 0 := by
        by_contra h
        have := discD_of_discCut_ne h
        simp only [discD, closedDisc, mem_ofPred_eq] at this hp
        linarith
      rw [p1bvsD, p1bvsD, h0, zero_mul, zero_mul]
  refine isFormRep_congr (fun i d k p => ?_) (fun j k x => ?_) hr
  · rcases hc : A.center i with z | z
    · rw [p1bv_discRep_inl A hc, p1bv_discRep_inl A hc]
      exact key _ _ _ _ _ _ (fun p hp => (hl _ (hne _ ((hS i p hp).1 z hc))).symm) p
    · rw [p1bv_discRep_inr A hc, p1bv_discRep_inr A hc]
      exact key _ _ _ _ _ _ (fun p hp => (hr' _ (hne _ ((hS i p hp).2 z hc))).symm) p
  · rcases A.node_cases j with hj | hj
    · rw [p1bv_neckS_inl A hA hj, p1bv_neckS_inl A hA hj, p1bvsN, p1bvsN]
      have e : p1byL ν (zyPS x) = p1byL ν' (zyPS x) := (hl _ (zyPS_ne_pt2 x)).symm
      rw [e]
    · rw [p1bv_neckS_inr A hA hj, p1bv_neckS_inr A hA hj, p1bvsN, p1bvsN]
      have e : p1byR ν (zyPS x) = p1byR ν' (zyPS x) := (hr' _ (zyPS_ne_pt2 x)).symm
      rw [e]

end Modify

end GWMemoir
