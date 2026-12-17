import GWMemoir.NTSplice
import GWMemoir.NTNodeTr
import GWMemoir.SaUnifInj

/-!
# The splicing inverse at a node of a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 2.49 (p. 50) and Lemma 2.48 (p. 47), on a chart `C : NTChart T c` of a tree of spheres;
the generalization of `saU_coord` (`GWMemoir.SaUnifInj`) and `p1np_coord`
(`GWMemoir.P1NP312Coord`) from the node of `twoSpheres` to the node `j` of `T`, with its necks
`X = ntNodeX C.A j`, `Y = ntNodeY C.A j`.

A section `η` along `c.fold` is read on the neck `j'` in the chart of `S²` at `e₂`:
`ntpcRd C η j' (s, t) = Γ⁻¹η(σ_{j'}(s, t))` (`ntDown c 1`), the reading of the neck blocks of `E_c`.

* `ntpcPair C η j`: the pair `(η ∘ σ_X(s + s₀, t), η ∘ σ_Y(-s + s₀, -t))` on the half cylinders,
  in these readings; `ntpc_glue_apply`: the glued function `⊕_a` of the pair on `Z_a`.
* `ntpcCaps C j`: the two nodal points of the node `j` and the polar caps `s ≥ s₀` of `X`, `Y`.
* `ntpcRd_contOn`, `ntpc_down_inj`: the readings are continuous on `s ≥ s₀`, and `Γ⁻¹` is
  injective there; `ntpc_node_inj`: distinct necks have distinct nodal points.
* `ntpc_coord_k`, `ntpc_caps_of_anti`: the statement for node pairs with anti-gluing part `0` at
  `0 < |b| < 1/2` (`saU_pair_zero` on the difference of the node pairs), coordinate by coordinate
  and on the caps.
* **`ntpc_coord`**: if `v`, `v'` lie in the splicing core (`ntProj C hβ a v = v`, `‖a‖ < a₁`),
  `a_j ≠ 0`, `v`, `v'` represent continuous sections `η`, `η'` with matching values, and the glued
  functions `⊕_{a_j}` of the pairs of `η`, `η'` at the node `j` agree on `Z_{a_j}`, then `η = η'`
  on the caps of the node `j`.  `ntpc_coord_at`: the same with the one-node projection
  `ntProjAt C hβ j (a_j)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "st" => Real.smoothTransition

/-! ## 1. The readings on the necks and the pair at a node -/

section Read

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The reading of `η` on the neck `j'`** in the chart of `S²` at `e₂`:
`(s, t) ↦ Γ⁻¹η(σ_{j'}(s, t))`. -/
def ntpcRd (η : Section E2 T.X) (j' : Fin C.A.nn) (p : ℝ × ℝ) : E2 :=
  ntDown c 1 η (T.X.polar (C.A.hol j') p)

lemma ntpcRd_eq (η : Section E2 T.X) (j' : Fin C.A.nn) (p : ℝ × ℝ) :
    ntpcRd C η j' p = tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.polar (C.A.hol j') p)) (pt 2 : S2)
      (c.fold (T.X.polar (C.A.hol j') p)) (η (T.X.polar (C.A.hol j') p)) := by
  change (1 : ℝ) • _ = _
  rw [one_smul]

lemma ntpcRd_int (η : Section E2 T.X) (j' : Fin C.A.nn) (s t : ℝ) (n : ℤ) :
    ntpcRd C η j' (s, t + n) = ntpcRd C η j' (s, t) := by
  simp only [ntpcRd, NodalSurface.polar_eq, expPolar_add_int]

lemma ntpcRd_per (η : Section E2 T.X) (j' : Fin C.A.nn) (s : ℝ) :
    Periodic (fun t => ntpcRd C η j' (s, t)) 1 := fun t => by
  simpa using ntpcRd_int C η j' s t 1

lemma ntpcRd_perN (η : Section E2 T.X) (j' : Fin C.A.nn) (s : ℝ) :
    Periodic (fun t => ntpcRd C η j' (s, -t)) 1 := fun t => by
  have e : -(t + 1) = -t + ((-1 : ℤ) : ℝ) := by push_cast; ring
  simp only [e, ntpcRd_int]

/-- **The pair of `η` at the node `j`** on the half cylinders:
`h⁺(s, t) = Γ⁻¹η(σ_X(s + s₀, t))`, `h⁻(s, t) = Γ⁻¹η(σ_Y(-s + s₀, -t))`. -/
def ntpcPair (η : Section E2 T.X) (j : Fin T.k) : (HalfP → E2) × (HalfN → E2) :=
  (fun z => (ntpcRd_per C η (ntNodeX C.A j) (z.1.1 + C.A.s0 (ntNodeX C.A j))).lift z.2,
    fun z => (ntpcRd_perN C η (ntNodeY C.A j) (-z.1.1 + C.A.s0 (ntNodeY C.A j))).lift z.2)

/-- **The glued function of the pair at the node `j`** on `Z_a`, in the polar coordinates of the
necks. -/
lemma ntpc_glue_apply (η : Section E2 T.X) (j : Fin T.k) (β : ℝ → ℝ) {R : ℝ} (ϑ : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) R) (t : ℝ) :
    glue β R ϑ (ntpcPair C η j) (⟨s, hs⟩, (t : S1)) =
      βa β R s • ntpcRd C η (ntNodeX C.A j) (s + C.A.s0 (ntNodeX C.A j), t) +
        (1 - βa β R s) •
          ntpcRd C η (ntNodeY C.A j) (-(s - R) + C.A.s0 (ntNodeY C.A j), -(t - ϑ)) := by
  change βa β R s • extP _ (s, (t : S1)) + (1 - βa β R s) • extN _ (sh R ϑ (s, (t : S1))) = _
  have e : sh R ϑ (s, (t : S1)) = (s - R, ((t - ϑ : ℝ) : S1)) := by
    simp [sh]
  rw [extP_of_nonneg _ hs.1, e, extN_of_nonpos _ (by linarith [hs.2])]
  rfl

/-- **The caps of the node `j`**: its two nodal points and the polar caps `s ≥ s₀` of its
necks. -/
def ntpcCaps (j : Fin T.k) : Set T.X.S :=
  {C.A.node (ntNodeX C.A j), C.A.node (ntNodeY C.A j)} ∪
    T.X.polar (C.A.hol (ntNodeX C.A j)) '' {p | C.A.s0 (ntNodeX C.A j) ≤ p.1} ∪
    T.X.polar (C.A.hol (ntNodeY C.A j)) '' {p | C.A.s0 (ntNodeY C.A j) ≤ p.1}

end Read

/-! ## 2. Continuity and injectivity of the readings -/

section Cont

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- `Γ⁻¹η` is continuous at the points mapped by `c.fold` into the chart at `e₂`. -/
lemma ntpc_down_contAt {η : Section E2 T.X} (hc : IsContSection c.fold η) {y : T.X.S}
    (hy : c.fold y ∈ (φp).source) : ContinuousAt (ntDown c 1 η) y := by
  have hU : (extChartAt 𝓘(ℝ, E2) (c.fold y)).source ∩ (φp).source ∈ 𝓝 (c.fold y) :=
    ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
      ⟨mem_extChartAt_source _, hy⟩
  have hev : ∀ᶠ y' in 𝓝 y, c.fold y' ∈ (extChartAt 𝓘(ℝ, E2) (c.fold y)).source ∩ (φp).source :=
    c.contMDiff_fold.continuous.continuousAt.preimage_mem_nhds hU
  have hM : ContinuousAt (fun y' => tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2)
      (c.fold y')) y :=
    ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (c.fold y) (pt 2 : S2)).continuousAt
      hU).comp c.contMDiff_fold.continuous.continuousAt
  refine (hM.clm_apply (hc y)).congr ?_
  filter_upwards [hev] with y' hy'
  change _ = (1 : ℝ) • _
  rw [one_smul]
  exact tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy'.1⟩, hy'.2⟩

/-- **The reading on the neck `j'` is continuous on `s ≥ s₀`.** -/
lemma ntpcRd_contOn {η : Section E2 T.X} (hc : IsContSection c.fold η) (j' : Fin C.A.nn) :
    ContinuousOn (ntpcRd C η j') {p | C.A.s0 j' ≤ p.1} := by
  intro p hp
  have h1 : ContinuousWithinAt (T.X.polar (C.A.hol j')) {p | C.A.s0 j' ≤ p.1} p :=
    C.A.continuousOn_polar j' p hp
  exact ((ntpc_down_contAt hc (C.fold_polar j' p hp)).comp_continuousWithinAt h1)

/-- `Γ⁻¹` is injective where `c(y)` lies in the chart at `e₂`. -/
lemma ntpc_down_inj {η η' : Section E2 T.X} {y : T.X.S} (hy : c.fold y ∈ (φp).source)
    (h : ntDown c 1 η y = ntDown c 1 η' y) : η y = η' y := by
  have e : ∀ ζ : Section E2 T.X, tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y)
      (ntDown c 1 ζ y) = ζ y := fun ζ => by
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y) ((1 : ℝ) • _) = _
    rw [one_smul, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩,
      mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]
  rw [← e η, ← e η', h]

/-- The two nodal points of the node `j` form a nodal pair. -/
lemma ntpc_nodes (j : Fin T.k) :
    s(C.A.node (ntNodeX C.A j), C.A.node (ntNodeY C.A j)) ∈ T.X.nodes := by
  rw [ntNodeX_spec, ntNodeY_spec]
  exact ⟨j, rfl⟩

/-- The nodal point of a neck lies in its cap. -/
lemma ntpc_node_mem_cap (j' : Fin C.A.nn) : C.A.node j' ∈ ntGlueCap C.A j' :=
  ⟨(C.A.isHol j').1, by rw [(C.A.isHol j').2.1, norm_zero]; exact (Real.exp_pos _).le⟩

/-- **Distinct necks have distinct nodal points** (the caps are disjoint). -/
lemma ntpc_node_inj {j₁ j₂ : Fin C.A.nn} (h : C.A.node j₁ = C.A.node j₂) : j₁ = j₂ := by
  by_contra hne
  exact Set.disjoint_left.1 (C.hG.capDisjoint j₁ j₂ hne) (ntpc_node_mem_cap C j₁)
    (h ▸ ntpc_node_mem_cap C j₂)

end Cont

/-! ## 3. The coordinates at a node -/

section Coord

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The neck blocks of a representative of `η` are the readings `Γ⁻¹η ∘ σ_{j'}`. -/
lemma ntpc_rep {w : (blocks C.A C.δ C.h0 C.hmono) 0} {ζ : Section E2 T.X}
    (hw : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ζ w) (j' : Fin C.A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0) (neckWL C.δ C.h0 C.hmono 0 (j', k) w) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 *
        (crd k (ntpcRd C ζ j' (x.1 + C.A.s0 j', x.2)) - crd k (ζ (C.A.node j'))) := by
  refine (hw.2 j' k).2.trans (Eventually.of_forall fun x => ?_)
  change st x.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (c.fold (T.X.polar (C.A.hol j') (x.1 + C.A.s0 j', x.2))) (c.fold (C.A.node j'))
      (c.fold (T.X.polar (C.A.hol j') (x.1 + C.A.s0 j', x.2)))
      (ζ (T.X.polar (C.A.hol j') (x.1 + C.A.s0 j', x.2)))) - crd k (ζ (C.A.node j'))) = _
  rw [C.fold_node j']
  simp only [ntpcRd_eq]

include hβ in
/-- **The node pairs at the node `j` and the glued function determine the readings on the caps**,
coordinate by coordinate: if the node pairs of `w`, `w'` at the node `j` have anti-gluing part
`0` for `0 < |b| < 1/2`, `w`, `w'` represent continuous sections `η`, `η'` with matching values,
and the glued functions `⊕_b` of the pairs of `η`, `η'` agree on `Z_b`, then the coordinate `k`
of `η`, `η'` agrees at the nodal point and of their readings on the caps `s ≥ s₀` of the two
necks. -/
theorem ntpc_coord_k {j : Fin T.k} {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2)
    {w w' : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hK : ∀ k, saAntiL C.δ C.h0 C.hmono hβ hb0 hb
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k w) = 0)
    (hK' : ∀ k, saAntiL C.δ C.h0 C.hmono hβ hb0 hb
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k w') = 0)
    {η η' : Section E2 T.X} (hc : IsContSection c.fold η) (hc' : IsContSection c.fold η')
    (hm : IsMatchingSection T.X η) (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η w)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' w')
    (hg : glue β (glLength b) (glTwist b) (ntpcPair C η j) =
      glue β (glLength b) (glTwist b) (ntpcPair C η' j))
    (k : Fin (Module.finrank ℝ E2)) :
    crd k (η (C.A.node (ntNodeX C.A j))) = crd k (η' (C.A.node (ntNodeX C.A j))) ∧
      (∀ p : ℝ × ℝ, C.A.s0 (ntNodeX C.A j) ≤ p.1 →
        crd k (ntpcRd C η (ntNodeX C.A j) p) = crd k (ntpcRd C η' (ntNodeX C.A j) p)) ∧
      ∀ p : ℝ × ℝ, C.A.s0 (ntNodeY C.A j) ≤ p.1 →
        crd k (ntpcRd C η (ntNodeY C.A j) p) = crd k (ntpcRd C η' (ntNodeY C.A j) p) := by
  set R := glLength b
  set ϑ := glTwist b
  have hR2 : 2 ≤ R := two_le_glLength hb0 hb
  have hR4 : 4 ≤ R := (four_lt_glLength hb0 hb).le
  set X := ntNodeX C.A j
  set Y := ntNodeY C.A j
  set sX := C.A.s0 X
  set sY := C.A.s0 Y
  set f : ℝ × ℝ → ℝ := fun x => crd k (ntpcRd C η X (max x.1 0 + sX, x.2)) -
    crd k (ntpcRd C η' X (max x.1 0 + sX, x.2)) with hf
  set g : ℝ × ℝ → ℝ := fun x => crd k (ntpcRd C η Y (max (-x.1) 0 + sY, -x.2)) -
    crd k (ntpcRd C η' Y (max (-x.1) 0 + sY, -x.2)) with hg'
  set c0 : ℝ := crd k (η (C.A.node X)) - crd k (η' (C.A.node X)) with hcdef
  have hcrd : Continuous (crd k : E2 → ℝ) := (crd k).continuous_of_finiteDimensional
  have hfc : Continuous f := by
    have hp : Continuous fun x : ℝ × ℝ => (max x.1 0 + sX, x.2) :=
      ((continuous_fst.max continuous_const).add continuous_const).prodMk continuous_snd
    have hmaps : ∀ x : ℝ × ℝ, (max x.1 0 + sX, x.2) ∈ {p : ℝ × ℝ | C.A.s0 X ≤ p.1} :=
      fun x => by
        change sX ≤ max x.1 0 + sX
        linarith [le_max_right x.1 0]
    exact (hcrd.comp ((ntpcRd_contOn C hc X).comp_continuous hp hmaps)).sub
      (hcrd.comp ((ntpcRd_contOn C hc' X).comp_continuous hp hmaps))
  have hgc : Continuous g := by
    have hp : Continuous fun x : ℝ × ℝ => (max (-x.1) 0 + sY, -x.2) :=
      ((continuous_fst.neg.max continuous_const).add continuous_const).prodMk continuous_snd.neg
    have hmaps : ∀ x : ℝ × ℝ, (max (-x.1) 0 + sY, -x.2) ∈ {p : ℝ × ℝ | C.A.s0 Y ≤ p.1} :=
      fun x => by
        change sY ≤ max (-x.1) 0 + sY
        linarith [le_max_right (-x.1) 0]
    exact (hcrd.comp ((ntpcRd_contOn C hc Y).comp_continuous hp hmaps)).sub
      (hcrd.comp ((ntpcRd_contOn C hc' Y).comp_continuous hp hmaps))
  have hfper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := by
    intro s t n
    simp only [hf, ntpcRd_int]
  have hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t) := by
    intro s t n
    have e : -(t + n) = -t + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [hg', e, ntpcRd_int]
  -- the matching values at the node
  have hmatch : ∀ ζ : Section E2 T.X, IsMatchingSection T.X ζ →
      ζ (C.A.node X) = ζ (C.A.node Y) := fun ζ hζ => hζ _ _ (ntpc_nodes C j)
  -- the remainders of the difference
  set aH : H (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0) :=
    neckWL C.δ C.h0 C.hmono 0 (X, k) w - neckWL C.δ C.h0 C.hmono 0 (X, k) w'
  set bH : H (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0) :=
    reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w) -
      reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w')
  have hae : (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0) aH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (f x - c0) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
        (neckWL C.δ C.h0 C.hmono 0 (X, k) w))
        (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0) (neckWL C.δ C.h0 C.hmono 0 (X, k) w')),
      ntpc_rep C hr X k, ntpc_rep C hr' X k] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
    simp only [hf, hcdef]
    by_cases hx : 0 ≤ x.1
    · rw [max_eq_left hx]; ring
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  have hbr : ∀ (w₀ : (blocks C.A C.δ C.h0 C.hmono) 0) (ζ : Section E2 T.X),
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ζ w₀ →
      IsMatchingSection T.X ζ →
      (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
        (reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w₀)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => st (-x.1) * (crd k (ntpcRd C ζ Y (max (-x.1) 0 + sY, -x.2)) -
          crd k (ζ (C.A.node X))) := by
    intro w₀ ζ hw hmw
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (ntpc_rep C hw Y k)
    filter_upwards [val_reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w₀), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    rw [e2]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    simp only [rfT, hn, zero_sub, ntpcRd_int, hmatch ζ hmw]
    by_cases hx : 0 ≤ -x.1
    · rw [max_eq_left hx]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  have hbe : (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0) bH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (-x.1) * (g x - c0) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
        (reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w)))
        (valCLM (3 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
          (reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w'))),
      hbr w η hr hm, hbr w' η' hr' hm'] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
    simp only [hg', hcdef]
    ring
  -- the anti-glued pair of the difference vanishes
  have hx : ntPairE C.δ C.h0 C.hmono X Y 0 k w - ntPairE C.δ C.h0 C.hmono X Y 0 k w' =
      (c0, qP C.δ C.h0 C.hmono 0 aH, qN C.δ C.h0 C.hmono 0 bH) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (neckBlock (A := C.ntAtlas) w X k).1 - (neckBlock (A := C.ntAtlas) w' X k).1 = c0
      rw [(hr.2 X k).1, (hr'.2 X k).1]
      rfl
    · change qPo 3 C.δ C.h0 C.hmono 0 (neckWL C.δ C.h0 C.hmono 0 (X, k) w) -
        qPo 3 C.δ C.h0 C.hmono 0 (neckWL C.δ C.h0 C.hmono 0 (X, k) w') =
          qP C.δ C.h0 C.hmono 0 aH
      rw [map_sub (qP C.δ C.h0 C.hmono 0)]
      rfl
    · change qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w)) -
        qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0 (neckWL C.δ C.h0 C.hmono 0 (Y, k) w')) =
          qN C.δ C.h0 C.hmono 0 bH
      rw [map_sub (qN C.δ C.h0 C.hmono 0)]
      rfl
  have hanti : (Phi C.δ C.h0 C.hmono hβ hR2 ϑ 0
      (c0, qP C.δ C.h0 C.hmono 0 aH, qN C.δ C.h0 C.hmono 0 bH)).2 = 0 := by
    have e : ∀ P P' : (scG C.δ C.h0 C.hmono R) 0, (P - P').2 = P.2 - P'.2 := fun _ _ => rfl
    have h1 : (Phi C.δ C.h0 C.hmono hβ hR2 ϑ 0 (ntPairE C.δ C.h0 C.hmono X Y 0 k w)).2 = 0 :=
      hK k
    have h2 : (Phi C.δ C.h0 C.hmono hβ hR2 ϑ 0 (ntPairE C.δ C.h0 C.hmono X Y 0 k w')).2 = 0 :=
      hK' k
    rw [← hx]
    refine (congrArg Prod.snd (map_sub (Phi C.δ C.h0 C.hmono hβ hR2 ϑ 0)
      (ntPairE C.δ C.h0 C.hmono X Y 0 k w) (ntPairE C.δ C.h0 C.hmono X Y 0 k w'))).trans ?_
    rw [e]
    exact (congrArg₂ (fun x y => x - y) h1 h2).trans (sub_self 0)
  -- the glued function of the difference vanishes
  have hglue : ∀ s ∈ Icc (0 : ℝ) R, ∀ t : ℝ,
      βa β R s * f (s, t) + (1 - βa β R s) * g (s - R, t - ϑ) = 0 := by
    intro s hs t
    have e := congrArg (crd k) (congrFun hg (⟨s, hs⟩, (t : S1)))
    rw [ntpc_glue_apply, ntpc_glue_apply] at e
    simp only [map_add, map_smul, smul_eq_mul] at e
    simp only [hf, hg', max_eq_left hs.1, max_eq_left (show 0 ≤ -(s - R) by linarith [hs.2])]
    linear_combination e
  obtain ⟨hc0, hva, hvb⟩ := saU_pair_zero hβ hR2 hR4 ϑ hae hbe hgper hanti hglue
  -- back to the functions
  have hfz : ∀ x : ℝ × ℝ, 0 < x.1 → f x = 0 := by
    have h := saU_zero_of_ae (F := fun x => st x.1 * f x)
      ((Real.smoothTransition.continuous.comp continuous_fst).mul hfc)
      (fun s t n => by simp only [hfper]) isOpen_Ioi (by
        filter_upwards [hva, hae] with x h1x h2x hx
        rw [← h1x hx, h2x, hc0, sub_zero])
    intro x hx
    rcases mul_eq_zero.1 (h x hx) with h0' | h0'
    · exact absurd h0' (Real.smoothTransition.pos_of_pos hx).ne'
    · exact h0'
  have hgz : ∀ x : ℝ × ℝ, x.1 < 0 → g x = 0 := by
    have h := saU_zero_of_ae (F := fun x => st (-x.1) * g x)
      ((Real.smoothTransition.continuous.comp continuous_fst.neg).mul hgc)
      (fun s t n => by simp only [hgper]) isOpen_Iio (by
        filter_upwards [hvb, hbe] with x h1x h2x hx
        rw [← h1x hx, h2x, hc0, sub_zero])
    intro x hx
    rcases mul_eq_zero.1 (h x hx) with h0' | h0'
    · exact absurd h0' (Real.smoothTransition.pos_of_pos (neg_pos.2 hx)).ne'
    · exact h0'
  refine ⟨sub_eq_zero.1 hc0, fun p hp => ?_, fun p hp => ?_⟩
  · have h := saU_extend_pos hfc hfz (s := p.1 - sX) (sub_nonneg.2 hp) p.2
    simp only [hf, max_eq_left (sub_nonneg.2 hp), sub_add_cancel] at h
    exact sub_eq_zero.1 h
  · have h := saU_extend_neg hgc hgz (s := sY - p.1) (by linarith) (-p.2)
    simp only [hg', neg_sub, max_eq_left (sub_nonneg.2 hp), sub_add_cancel, neg_neg] at h
    exact sub_eq_zero.1 h

include hβ in
/-- **The node pairs at the node `j` and the glued function determine the section on the caps
of the node `j`**: under the hypotheses of `ntpc_coord_k`, `η = η'` on `ntpcCaps C j`. -/
theorem ntpc_caps_of_anti {j : Fin T.k} {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2)
    {w w' : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hK : ∀ k, saAntiL C.δ C.h0 C.hmono hβ hb0 hb
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k w) = 0)
    (hK' : ∀ k, saAntiL C.δ C.h0 C.hmono hβ hb0 hb
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k w') = 0)
    {η η' : Section E2 T.X} (hc : IsContSection c.fold η) (hc' : IsContSection c.fold η')
    (hm : IsMatchingSection T.X η) (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η w)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' w')
    (hg : glue β (glLength b) (glTwist b) (ntpcPair C η j) =
      glue β (glLength b) (glTwist b) (ntpcPair C η' j)) :
    EqOn η η' (ntpcCaps C j) := by
  have H := ntpc_coord_k C hβ hb0 hb hK hK' hc hc' hm hm' hr hr' hg
  have hX : η (C.A.node (ntNodeX C.A j)) = η' (C.A.node (ntNodeX C.A j)) :=
    (Module.finBasis ℝ E2).ext_elem fun k => by
      simpa only [Module.Basis.coord_apply] using (H k).1
  have hrd : ∀ j' : Fin C.A.nn, (j' = ntNodeX C.A j ∨ j' = ntNodeY C.A j) →
      ∀ p : ℝ × ℝ, C.A.s0 j' ≤ p.1 →
        η (T.X.polar (C.A.hol j') p) = η' (T.X.polar (C.A.hol j') p) := by
    intro j' hj' p hp
    refine ntpc_down_inj (C.fold_polar j' p hp) ?_
    change ntpcRd C η j' p = ntpcRd C η' j' p
    refine (Module.finBasis ℝ E2).ext_elem fun k => ?_
    rcases hj' with rfl | rfl
    · simpa only [Module.Basis.coord_apply] using (H k).2.1 p hp
    · simpa only [Module.Basis.coord_apply] using (H k).2.2 p hp
  rintro y (((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
  · exact hX
  · rw [← hm _ _ (ntpc_nodes C j), ← hm' _ _ (ntpc_nodes C j)]
    exact hX
  · exact hrd _ (Or.inl rfl) p hp
  · exact hrd _ (Or.inr rfl) p hp

include hβ in
/-- **The splicing inverse at the node `j`**: if `v`, `v'` lie in the splicing core over `a`
(`π_a v = v`, `π_a v' = v'`, `‖a‖ < a₁`), `a_j ≠ 0`, `v`, `v'` represent continuous sections `η`,
`η'` along `c.fold` with matching values, and the glued functions `⊕_{a_j}` of the pairs of `η`,
`η'` at the node `j` agree on `Z_{a_j}`, then `η = η'` on the caps of the node `j`. -/
theorem ntpc_coord {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) {j : Fin T.k} (ha : a j ≠ 0)
    {v v' : (ntEuSc C) 0} (hv : ntProj C hβ a v = v) (hv' : ntProj C hβ a v' = v')
    {η η' : Section E2 T.X} (hc : IsContSection c.fold η) (hc' : IsContSection c.fold η')
    (hm : IsMatchingSection T.X η) (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' v'.1)
    (hg : glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η j) =
      glue β (glLength (a j)) (glTwist (a j)) (ntpcPair C η' j)) :
    EqOn η η' (ntpcCaps C j) :=
  ntpc_caps_of_anti C hβ ha (ntSpA1_half C (ntSp_coord C h j))
    (fun k => (ntProj_eq_self_iff C hβ h v).1 hv j ha k)
    (fun k => (ntProj_eq_self_iff C hβ h v').1 hv' j ha k) hc hc' hm hm' hr hr' hg

/-- The node pairs at `j` of a `v` with `ntProjAt C hβ j b v = v` have anti-gluing part `0`. -/
lemma ntpc_anti_at {j : Fin T.k} {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < ntSpA1 C) {v : (ntEuSc C) 0}
    (hv : ntProjAt C hβ j b v = v) (k : Fin (Module.finrank ℝ E2)) :
    saAntiL C.δ C.h0 C.hmono hβ hb0 (ntSpA1_half C hb)
      (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k v.1) = 0 := by
  have e : ntSpPair C j k 0 (ntProjAt C hβ j b v) =
      ntSpPair C j k 0 v + ntSpPair C j k 0 (ntSpD C hβ j b v) := map_add _ _ _
  have h := ntAnti_D C hβ hb0 hb v j k
  rw [← e, hv] at h
  exact h

include hβ in
/-- **The splicing inverse at the node `j`, for the one-node projection**: the same as
`ntpc_coord` with `ntProjAt C hβ j b v = v`, `ntProjAt C hβ j b v' = v'`, `0 < |b| < a₁`. -/
theorem ntpc_coord_at {j : Fin T.k} {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < ntSpA1 C)
    {v v' : (ntEuSc C) 0} (hv : ntProjAt C hβ j b v = v) (hv' : ntProjAt C hβ j b v' = v')
    {η η' : Section E2 T.X} (hc : IsContSection c.fold η) (hc' : IsContSection c.fold η')
    (hm : IsMatchingSection T.X η) (hm' : IsMatchingSection T.X η')
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v.1)
    (hr' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η' v'.1)
    (hg : glue β (glLength b) (glTwist b) (ntpcPair C η j) =
      glue β (glLength b) (glTwist b) (ntpcPair C η' j)) :
    EqOn η η' (ntpcCaps C j) :=
  ntpc_caps_of_anti C hβ hb0 (ntSpA1_half C hb) (ntpc_anti_at C hβ hb0 hb hv)
    (ntpc_anti_at C hβ hb0 hb hv') hc hc' hm hm' hr hr' hg

end Coord

end GWMemoir
