import GWMemoir.Torus4GlobS1
import GWMemoir.NodeProp24Mob

/-!
# The chart maps of `13 | 24` and `14 | 23` into the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 30),
§3.3 (Theorem 3.13, Lemma 3.17, pp. 70–74), for the family of `GWMemoir.Torus4Glob`.

The nodal chart of the splitting `s` has the objects of the chart `12 | 34` with the marked points
relabelled by `σ_s` (`t4gSigma`).  Over `a ≠ 0` the relabelled normal form `S(λ)` is again a
normal form, through a Möbius map `M_{s, λ}` (`t4gMob`, `t4gDomIso`):

* `13 | 24`, `σ = (2 3)`: the points `1, 0, ∞, λ` (in the coordinate `χ`) go to `1, ∞, 0, 1/λ`
  under `z ↦ 1/z`;
* `14 | 23`, `σ = (2 4)`: the points `1, λ, 0, ∞` go to `1, ∞, 0, 1 - λ` under
  `z ↦ (1 - λ) z / (z - λ)`.

So the chart map of the splitting `s` is the chart map of `12 | 34` followed by the self-map
`μ_s(κ, [ξ]) = (m_s(κ), [ξ ∘ M_{s, κ}⁻¹])` of the smooth chart, `m_s(κ) = 1/κ`, `1 - κ`.  The
sc-smoothness of `μ_s` (reparametrization of `H^{3,δ₀}(S², E)` by a family of Möbius maps
depending smoothly on `κ`) is the statement `T4gSmRel s`; it concerns the smooth chart only and
does not depend on the nodal data.

* `t4gMs`, `t4gMsΛ`, `t4gMob`, **`t4gDomIso`**: `S(κ)` relabelled by `σ_s` is isomorphic to
  `S(m_s κ)` through `M_{s, κ}`; `t4g_sm_rel_iso` for the stable maps.
* `T4gSmRel`, `t4gSmRel_zero` (`μ₀ = id`).
* `t4gMs_tendsto`: `m_s(λ(a))` tends to the end of `s` (`0`, `∞`, `1`) as `a → 0`.
* **`t4g_nodeChartE_rel`**: `T4gNodeSmSc` and `T4gSmRel s` give the chart map of the splitting
  `s` with its end; **`t4g_nodeChartE_all_rel`**, **`memoir_polyfold_structure_torus4_glob_rel`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The relabelled normal forms -/

section Mob

/-- **The fourth point of the relabelled normal form**: `κ`, `1/κ`, `1 - κ` for the splittings
`12 | 34`, `13 | 24`, `14 | 23`. -/
def t4gMs (s : Fin 3) (κ : ℂ) : ℂ := ![κ, κ⁻¹, 1 - κ] s

lemma t4gMs_mem (s : Fin 3) {κ : ℂ} (h : κ ∈ torus4ΛStd) : t4gMs s κ ∈ torus4ΛStd := by
  obtain ⟨h0, h1⟩ := torus4ΛStd_spec κ h
  fin_cases s
  · exact ⟨h0, h1⟩
  · refine ⟨inv_ne_zero h0, fun e => h1 ?_⟩
    change κ⁻¹ = 1 at e
    exact inv_eq_one.1 e
  · refine ⟨sub_ne_zero.2 (Ne.symm h1), fun e => h0 ?_⟩
    change 1 - κ = 1 at e
    linear_combination -e

/-- `m_s` on `Λ₀ = ℂ \ {0, 1}`. -/
def t4gMsΛ (s : Fin 3) (κ : torus4ΛStd) : torus4ΛStd := ⟨t4gMs s κ, t4gMs_mem s κ.2⟩

/-- `z ↦ 1/z` (the Möbius map of `(0, 1, 1, 0)`). -/
def t4gMob1 : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeProp24_mobD (p := 0) (q := 1) (r := 1) (t := 0) (by norm_num)

lemma t4gMob2_det {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) : (1 - κ) * -κ - 0 * 1 ≠ 0 := by
  have : (1 - κ) * -κ - 0 * 1 = -((1 - κ) * κ) := by ring
  rw [this, neg_ne_zero]
  exact mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) h0

/-- `z ↦ (1 - κ) z / (z - κ)` (the Möbius map of `(1 - κ, 0, 1, -κ)`). -/
def t4gMob2 (κ : torus4ΛStd) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeProp24_mobD (p := 1 - (κ : ℂ)) (q := 0) (r := 1) (t := -(κ : ℂ))
    (t4gMob2_det (torus4ΛStd_spec κ.1 κ.2).1 (torus4ΛStd_spec κ.1 κ.2).2)

/-- **The Möbius map `M_{s, κ}`**: the identity, `z ↦ 1/z`, `z ↦ (1 - κ) z / (z - κ)`. -/
def t4gMob (s : Fin 3) (κ : torus4ΛStd) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (![Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞, t4gMob1, t4gMob2 κ] :
    Fin 3 → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) s

lemma t4gMob_holo (s : Fin 3) (κ : torus4ΛStd) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4gMob s κ) y).comp (jStdMap y) =
      (jStdMap (t4gMob s κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4gMob s κ) y) := by
  fin_cases s
  · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y).comp (jStdMap y) =
      (jStdMap y).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y)
    rw [mfderiv_id]
    rfl
  · exact nodeProp24_mobD_holo _ y
  · exact nodeProp24_mobD_holo _ y

lemma t4g_chi_one : (pt 0 : S2) = nodeU_chart.symm 1 := nodeSa_chi_symm_one.symm

lemma t4g_chi_zero : (pt 2 : S2) = nodeU_chart.symm 0 := nodeSa_chi_symm_zero.symm

/-- `M_{1}` on the four points. -/
lemma t4gMob1_pts (κ : ℂ) (h0 : κ ≠ 0) :
    t4gMob1 (pt 0) = pt 0 ∧ t4gMob1 (pt 2) = -pt 2 ∧ t4gMob1 (-pt 2) = pt 2 ∧
      t4gMob1 (nodeU_chart.symm κ) = nodeU_chart.symm κ⁻¹ := by
  have hd : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [t4g_chi_one]
    refine (nodeProp24_mobD_apply hd (nodeSa_chi_symm_ne 1)
      (by rw [nodeSa_chi_chi_symm]; norm_num)).trans ?_
    rw [nodeSa_chi_chi_symm]; norm_num
  · refine nodeProp24_mobD_pole hd one_ne_zero nodeSa_pt2_ne_neg ?_
    rw [t4g_chi_zero, nodeSa_chi_chi_symm]; ring
  · change nodeProp24_mobD hd (-pt 2) = pt 2
    rw [nodeProp24_mobD_of_rne hd one_ne_zero, nodeSaMfd_mob_neg, zero_div, t4g_chi_zero]
  · refine (nodeProp24_mobD_apply hd (nodeSa_chi_symm_ne κ)
      (by rw [nodeSa_chi_chi_symm]; simpa using h0)).trans ?_
    rw [nodeSa_chi_chi_symm, zero_mul, zero_add, one_mul, add_zero, one_div]

/-- `M_{2, κ}` on the four points. -/
lemma t4gMob2_pts (κ : torus4ΛStd) :
    t4gMob2 κ (pt 0) = pt 0 ∧ t4gMob2 κ (nodeU_chart.symm κ) = -pt 2 ∧
      t4gMob2 κ (pt 2) = pt 2 ∧ t4gMob2 κ (-pt 2) = nodeU_chart.symm (1 - κ) := by
  obtain ⟨h0, h1⟩ := torus4ΛStd_spec κ.1 κ.2
  have hd := t4gMob2_det h0 h1
  have h1' : (1 : ℂ) - κ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [t4g_chi_one]
    refine (nodeProp24_mobD_apply hd (nodeSa_chi_symm_ne 1)
      (by rw [nodeSa_chi_chi_symm]; simpa [sub_eq_add_neg] using h1')).trans ?_
    rw [nodeSa_chi_chi_symm]
    congr 1
    rw [div_eq_one_iff_eq (by simpa [sub_eq_add_neg] using h1')]
    ring
  · refine nodeProp24_mobD_pole hd one_ne_zero (nodeSa_chi_symm_ne _) ?_
    rw [nodeSa_chi_chi_symm]; ring
  · rw [t4g_chi_zero]
    refine (nodeProp24_mobD_apply hd (nodeSa_chi_symm_ne 0)
      (by rw [nodeSa_chi_chi_symm]; simpa using h0)).trans ?_
    rw [nodeSa_chi_chi_symm]; congr 1; simp
  · change nodeProp24_mobD hd (-pt 2) = _
    rw [nodeProp24_mobD_of_rne hd one_ne_zero, nodeSaMfd_mob_neg, div_one]

/-- **`M_{s, κ}` maps the relabelled marked points of `S(κ)` to those of `S(m_s κ)`.** -/
lemma t4gMob_marked (s : Fin 3) (κ : torus4ΛStd) (i : Fin 4) :
    t4gMob s κ (nodeDef212_pts κ (t4gSigma s i)) = nodeDef212_pts (t4gMs s κ) i := by
  obtain ⟨h0, -⟩ := torus4ΛStd_spec κ.1 κ.2
  obtain ⟨a0, a2, a1, a3⟩ := t4gMob1_pts κ h0
  obtain ⟨b0, b3, b2, b1⟩ := t4gMob2_pts κ
  fin_cases s <;> fin_cases i
  all_goals first
    | rfl
    | exact a0 | exact a1 | exact a2 | exact a3
    | exact b0 | exact b1 | exact b2 | exact b3

variable {Λ₀ : TopologicalSpace.Opens ℂ}

/-- **The relabelled normal form**: `S(κ)` with the marked points relabelled by `σ_s` is
isomorphic to `S(m_s κ)` through `M_{s, κ}`. -/
def t4gDomIso (s : Fin 3) (κ : torus4ΛStd) :
    ((torus4Dom torus4ΛStd torus4ΛStd_spec κ).relabelMarked (t4gSigma s)).Iso
      (torus4Dom torus4ΛStd torus4ΛStd_spec (t4gMsΛ s κ)) where
  φ := t4gMob s κ
  holo := t4gMob_holo s κ
  marked := t4gMob_marked s κ
  nodes := by
    change Sym2.map (t4gMob s κ) '' (∅ : Set (Sym2 S2)) = ∅
    exact image_empty _

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The stable maps**: if `π ∘ ξ' ∘ M_{s, κ} = π ∘ ξ`, then `π ∘ ξ` on `S(κ)` relabelled by
`σ_s` is isomorphic to `π ∘ ξ'` on `S(m_s κ)`. -/
theorem t4g_sm_rel_iso (s : Fin 3) (κ : torus4ΛStd) (x x' : (secSc As δs h0s hmonos) 0)
    (d : ℝ) (hx : ∀ y : S2, torusPi L (torusEta x' (t4gMob s κ y)) = torusPi L (torusEta x y)) :
    Nonempty (StableMap.Iso
      ((torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew κ x d).relabelMarked (t4gSigma s))
      (torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew (t4gMsΛ s κ) x' d)) :=
  ⟨⟨t4gDomIso s κ, hx⟩⟩

end Mob

/-! ## 2. The relabelling of the smooth chart -/

section Rel

variable (L : TorusLattice E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos
local notation "TP" => torus4Poly torus4ΛStd L As δs h0s hmonos

/-- **The relabelling of the smooth chart is sc-smooth**: there is an sc-diffeomorphism `μ` of
`Λ₀ × E₀ / Λ'` with `μ(κ, [ξ]) = (m_s κ, [ξ'])`, `π ∘ ξ' ∘ M_{s, κ} = π ∘ ξ`
(reparametrization of `H^{3,δ₀}(S², E)` by the Möbius maps `M_{s, κ}⁻¹`, smooth in `κ`). -/
def T4gSmRel (s : Fin 3) : Prop :=
  ∃ μ ν : TO → TO, (TP).IsScDiffeoOn (TP) μ ν univ univ ∧
    ∀ (κ : torus4ΛStd) (x : (secSc As δs h0s hmonos) 0), ∃ x' : (secSc As δs h0s hmonos) 0,
      μ (κ, ULift.up (QuotientAddGroup.mk x)) =
        (t4gMsΛ s κ, ULift.up (QuotientAddGroup.mk x')) ∧
      ∀ y : S2, torusPi L (torusEta x' (t4gMob s κ y)) = torusPi L (torusEta x y)

/-- For `12 | 34` the relabelling is the identity. -/
theorem t4gSmRel_zero : T4gSmRel L As δs h0s hmonos 0 :=
  ⟨id, id, MPolyfold.isScDiffeoOn_id isOpen_univ, fun _ x => ⟨x, rfl, fun _ => rfl⟩⟩

end Rel

/-! ## 3. The ends -/

section Ends

/-- **`m_s(λ(a))` tends to the end of the splitting `s`** (`0`, `∞`, `1`) as `a → 0`. -/
theorem t4gMs_tendsto (s : Fin 3) {B : Set ℂ} (hB : B ∈ t4gEndF s) :
    ∃ ε > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → t4gMs s (t4gLam a) ∈ B := by
  fin_cases s
  · exact t4gLam_tendsto_zero hB
  · change B ∈ cocompact ℂ at hB
    obtain ⟨K, hK, hKB⟩ := mem_cocompact.1 hB
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    set R' := max R 0 + 1 with hR'
    have hR'pos : 0 < R' := by positivity
    obtain ⟨ε, hε, hε'⟩ := t4gLam_tendsto_zero (B := Metric.ball 0 R'⁻¹)
      (Metric.ball_mem_nhds _ (inv_pos.2 hR'pos))
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun a ha0 ha => ?_⟩
    have hl := hε' a ha0 (lt_of_lt_of_le ha (min_le_left _ _))
    have hl0 : t4gLam a ≠ 0 := t4gLam_ne_zero ha0 (lt_of_lt_of_le ha (min_le_right _ _))
    rw [Metric.mem_ball, dist_zero_right] at hl
    change (t4gLam a)⁻¹ ∈ B
    refine hKB fun hK' => ?_
    have h1 := hR hK'
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv] at h1
    have h2 : R' < ‖t4gLam a‖⁻¹ := by
      rw [lt_inv_comm₀ hR'pos (norm_pos_iff.2 hl0)]
      exact hl
    have h3 : R ≤ max R 0 := le_max_left _ _
    linarith
  · change B ∈ 𝓝 (1 : ℂ) at hB
    have hc : ContinuousAt (fun z : ℂ => 1 - z) 0 := by fun_prop
    have hB' : (fun z : ℂ => 1 - z) ⁻¹' B ∈ 𝓝 (0 : ℂ) :=
      hc.preimage_mem_nhds (by rw [sub_zero]; exact hB)
    exact t4gLam_tendsto_zero hB'

end Ends

/-! ## 4. The chart maps of the three splittings -/

section Chart

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

variable {L hsq hskew As δs h0s hmonos c}

/-- **The object of the nodal chart `(s, j)` over `a ≠ 0`** is `π ∘ ξ` on `S(λ(a))` relabelled
by `σ_s`, for every `ξ` with `π ∘ ξ = u_p`. -/
theorem t4g_node_eq_smooth_rel (s : Fin 3) {j : Fin N} (p : (PN s j).O) (ha0 : p.down.1.1 ≠ 0)
    (x : (secSc As δs h0s hmonos) 0)
    (hx : torusPi L ∘ torusEta x = nodeQ_u (c j).q Neck.stdCutoff p.down.1.1 (saQEta p.down)) :
    ((PN s j).obj p).1 =
      (torus4StableMap torus4ΛStd torus4ΛStd_spec L hsq hskew
        ⟨t4gLam p.down.1.1, t4gLam_mem ha0 (saQCore_half p.down)⟩ x (nodeWeights 0)).relabelMarked
        (t4gSigma s) := by
  change t4nObj (torusOmega L J₀ hsq hskew) (t4gSigma s) p.down = _
  unfold t4nObj saQObj
  rw [dif_neg ha0]
  exact t4g_stableMap_eq rfl (heq_of_eq hx.symm)

/-- **The chart map of the splitting `s` with its end**, from the chart map of `12 | 34` and the
relabelling of the smooth chart: `τ_s = μ_s ∘ τ`. -/
theorem t4g_nodeChartE_rel {s : Fin 3} {j : Fin N} (H0 : T4gNodeSmSc L hsq As δs h0s hmonos c j)
    (HR : T4gSmRel L As δs h0s hmonos s) :
    T4gNodeChartE L hsq hskew As δs h0s hmonos c s j := by
  obtain ⟨ξ, g, hξ, hd⟩ := H0
  obtain ⟨μ, ν, hμ, hrel⟩ := HR
  set τ := t4gTau L hsq As δs h0s hmonos c j ξ with hτ
  have hτp : ∀ p : (PN s j).O, ∀ hp : p.down.1.1 ≠ 0,
      τ p = (⟨t4gLam p.down.1.1, t4gLam_mem hp (saQCore_half p.down)⟩,
        ULift.up (QuotientAddGroup.mk (ξ p.down))) := fun p hp => by
    rw [hτ]; unfold t4gTau; rw [dif_neg hp]
  have hμ' := hμ.restrict hd.isOpen_target (subset_univ _)
  have hc := hμ'.comp hd
  refine ⟨μ ∘ τ, g ∘ ν, ⟨t4g_isScDiffeoOn_image hc, fun q hq => ?_, fun q z f => ?_⟩, ?_⟩
  · have hq' : q.down.1.1 ≠ 0 := hq
    obtain ⟨x', hx', hy⟩ := hrel ⟨t4gLam q.down.1.1, t4gLam_mem hq' (saQCore_half q.down)⟩
      (ξ q.down)
    rw [t4g_node_eq_smooth_rel s q hq' (ξ q.down) (hξ q.down hq')]
    change Nonempty (StableMap.Iso _ ((PS).obj (μ (τ q))).1)
    rw [hτp q hq', hx']
    exact t4g_sm_rel_iso L hsq hskew s _ (ξ q.down) x' (nodeWeights 0) hy
  · obtain ⟨f⟩ := f
    exact t4g_ne_zero_of_iso_sm f
  · intro B hB
    obtain ⟨ε, hε, hε'⟩ := t4gMs_tendsto s hB
    refine ⟨ε, hε, fun p hp hpε => ?_⟩
    have hp' : p.down.1.1 ≠ 0 := hp
    obtain ⟨x', hx', -⟩ := hrel ⟨t4gLam p.down.1.1, t4gLam_mem hp' (saQCore_half p.down)⟩
      (ξ p.down)
    change t4gK L hsq hskew As δs h0s hmonos c (μ (τ p)) ∈ B
    unfold t4gK
    rw [hτp p hp', hx']
    exact hε' _ hp' hpε

/-- **The chart maps with their ends for all three splittings**, from `T4gNodeSmSc` (`12 | 34`)
and the relabellings `T4gSmRel` of the smooth chart for `13 | 24` and `14 | 23`. -/
theorem t4g_nodeChartE_all_rel (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos c j)
    (HR : ∀ s, s ≠ 0 → T4gSmRel L As δs h0s hmonos s) :
    ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j := fun s j => by
  by_cases hs : s = 0
  · subst hs
    exact t4g_nodeChartE_rel (H0 j) (t4gSmRel_zero L As δs h0s hmonos)
  · exact t4g_nodeChartE_rel (H0 j) (HR s hs)

variable (hskew) in
/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), from the chart map of `12 | 34` (in its local form
`T4gNodeSmScLoc`), the relabellings of the smooth chart (`T4gSmRel`, `s = 1, 2`), the transitions
between nodal charts of the same splitting over `a = 0`, and properness near the nodal points. -/
theorem memoir_polyfold_structure_torus4_glob_rel
    (H0 : ∀ j, T4gNodeSmScLoc L hsq As δs h0s hmonos c j)
    (HR : ∀ s, s ≠ 0 → T4gSmRel L As δs h0s hmonos s)
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j')
    (P : ∀ s j, T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) := by
  have H := t4g_nodeChartE_all_rel (hskew := hskew)
    (fun j => t4g_nodeSmSc_of_loc hskew (H0 j)) HR
  exact ⟨H, memoir_polyfold_structure_torus4_glob_proper H HS P⟩

end Chart

end GWMemoir
