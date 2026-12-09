import GWMemoir.Torus4GlobS1
import GWMemoir.GwIsoIsoRep
import GWMemoir.SobInvGlued
import GWMemoir.LinearCRSphere

/-!
# The lift `ξ_p` of the glued map into the smooth chart of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the space
`H^{3,δ₀}_c(S, u*TQ)`, p. 66), §3.3 (Lemma 3.17, pp. 72–74), for the family of
`GWMemoir.Torus4Glob`.

For a point `p = (a, v)` of `O_q`, `a ≠ 0`, the glued map into the torus is
`u_p = π ∘ (φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹) : S² → T^{2n}` (`nodeQ_u`; the charts of the torus are
local inverses of `π`).  The map `φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹ = nodeSec_u a` is locally `H³` at
every point of `S²` (`sobInv_u_hloc`), so it has local representatives in every disc block of a
section atlas of `sphere3`.  These blocks are elements of `H^{3,δ₀}(S², E)` with section `u_p`'s
lift: this is the block representative `ξ_p` of the first half of `T4gNodeSmScLoc`.

* `t4m_disc`: on an atlas of `sphere3` along a constant map, the disc representatives of a
  locally `H³` map `S² → E` lie in `H^{3,δ}` for every `δ ≥ 0` (the disc pieces are compact, so
  the weight does not change the class);
* **`t4mSec`**, **`t4mSec_eta`**: the element of `H^{3,δ₀}(S², E)` (`secSc`) represented by a
  locally `H³` map `η : S² → E`, and its section is `η`;
* `t4m_nodeQ_u`: `u_p = π ∘ nodeSec_u a`;
* **`t4mXi`**, **`t4m_lift`**: `ξ_p = t4mSec (nodeSec_u a)` for `a ≠ 0`, with
  `π ∘ ξ_p = u_p`, the first half of `T4gNodeSmScLoc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Blocks of a locally `H³` map on an atlas of `sphere3` -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}

/-- Along a constant map the tangent coordinate change is the identity. -/
lemma t4m_tcc (v : E) : tangentCoordChange 𝓘(ℝ, E) q' q' q' v = v :=
  tangentCoordChange_self (mem_extChartAt_source q')

/-- **The disc representatives of a locally `H³` map lie in `H^{3,δ}`**, on an atlas along a
constant map of a surface whose charts are onto `ℝ²`. -/
theorem t4m_disc_gen {m : ℕ} {X : NodalSurface m}
    (hX : ∀ x : X.S, (extChartAt 𝓘(ℝ, E2) x).target = univ)
    {A : SectionAtlas (E := E) X (fun _ => q')} {η : X.S → E} (hη : ∀ y, SobInvHloc 3 η y)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H 3 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k η := by
  set c : X.S := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set z := e c
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have hG : ∀ p, SobInvAt saGL 3 (fun p => η (e.symm (sobInv_pl sobInv_LE2 z ε p))) p := by
    intro p
    set v := sobInv_pl sobInv_LE2 z ε p
    have hv : v ∈ e.target := by rw [hX]; trivial
    have hy : e.symm v ∈ (chartAt E2 c).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact e.map_target hv
    have h1 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy η).1 (hη _)
    have hc1 : (⇑(chartAt E2 c) : X.S → E2) = ⇑(extChartAt 𝓘(ℝ, E2) c) := by simp
    have hc2 : (⇑(chartAt E2 c).symm : E2 → X.S) = ⇑(extChartAt 𝓘(ℝ, E2) c).symm := by simp
    rw [hc1, hc2, e.right_inv hv] at h1
    exact h1.comp (ψ := sobInv_pl sobInv_LE2 z ε) (φ := sobInv_plInv sobInv_LE2 z ε) rfl
      (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
        sobInv_plInv_pl sobInv_LE2 z hε q,
        (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
  set F : ℝ × ℝ → ℝ := fun p => discCut p *
    crdL k (η (e.symm (sobInv_pl sobInv_LE2 z ε p))) with hFdef
  have hF : ∀ p, SobInvAt saGL 3 F p := fun p =>
    (gwIsoIR_sobInvAt_clm (hG p) (crdL k)).smul (h := discCut)
      (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)
  have hFe : discRep A i k η = F := by
    funext p
    simp only [discRep, t4m_tcc, hFdef, crdL_apply, NodalSurface.discPt, sobInv_place_eq]
    rfl
  obtain ⟨u, hu⟩ := gwIsoIL_good (k := 3) isCompact_closedDisc closedDisc_sub
    (fun x hx => by rw [hFdef]; simp only [discCut_eq_zero hx, zero_mul])
    (fun z _ => hF z) hδ
  exact ⟨u, hu.trans (EventuallyEq.of_eq hFe.symm)⟩

variable {A : SectionAtlas (E := E) sphere3 (fun _ => q')} {η : S2 → E}

/-- The disc representatives on an atlas of `sphere3`. -/
theorem t4m_disc (hη : ∀ y, SobInvHloc 3 η y) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H 3 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k η :=
  t4m_disc_gen (X := sphere3) S2_target hη i k hδ

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The blocks of a locally `H³` map** on an atlas of `sphere3` (there are no neck blocks). -/
def t4mBlocks (hη : ∀ y, SobInvHloc 3 η y) : (blocks A δ h0 hmono) 0 :=
  (fun ik => (t4m_disc (A := A) hη ik.1 ik.2 (Neck.δ_nonneg δ h0 hmono 0)).choose,
    fun jk => ((isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A).false jk.1).elim)

variable {δ h0 hmono}

/-- **The blocks represent the map.** -/
theorem t4mBlocks_isRep (hη : ∀ y, SobInvHloc 3 η y) :
    IsRep (A := A) η (t4mBlocks δ h0 hmono hη) :=
  ⟨fun i k => (t4m_disc (A := A) hη i k (Neck.δ_nonneg δ h0 hmono 0)).choose_spec,
    fun j _ => ((isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A).false j).elim⟩

/-- A locally `H³` map is a continuous section along the constant map. -/
lemma t4m_isContSection (hη : ∀ y, SobInvHloc 3 η y) :
    IsContSection (fun _ : sphere3.S => q') η := fun x => by
  simp only [t4m_tcc]
  exact (hη x).continuousAt

/-- **The blocks lie in `H^{3,δ₀}(S², E)`.** -/
theorem t4mBlocks_mem (hη : ∀ y, SobInvHloc 3 η y) :
    t4mBlocks (A := A) δ h0 hmono hη ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _
    ⟨η, t4m_isContSection hη, fun _ _ h => absurd h (notMem_empty _),
      t4mBlocks_isRep hη⟩

variable (A) in
/-- **The element of `H^{3,δ₀}(S², E)` represented by a locally `H³` map `η : S² → E`.** -/
def t4mSec (hη : ∀ y, SobInvHloc 3 η y) : (secSc A δ h0 hmono) 0 :=
  ⟨t4mBlocks δ h0 hmono hη, (ScBanach.mem_levelSub _).2 (t4mBlocks_mem hη)⟩

/-- **The section of `t4mSec η` is `η`.** -/
theorem t4mSec_eta (hη : ∀ y, SobInvHloc 3 η y) : torusEta (t4mSec A (δ := δ) (h0 := h0)
    (hmono := hmono) hη) = η :=
  eq_of_isRep (rfl : sphere3.nodes = ∅) (fun _ => rfl) (torusEta_spec _).1
    (t4m_isContSection hη) (torusEta_spec _).2.1 (t4mBlocks_isRep hη)

end Blocks

/-! ## 2. The lift of the glued map -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L) (j : Fin N)

local notation "OQ" => t4gOQ L hsq (c j)

/-- **The glued map into the torus is `π` of the glued map into `E`**: the charts of the torus
are local inverses of `π`. -/
lemma t4m_nodeQ_u (q : TorusQ L) (β : ℝ → ℝ) (a : ℂ) (η : twoSpheres.S → E) :
    nodeQ_u q β a η = torusPi L ∘ nodeSec_u β a (nodeQ_c q) η := by
  funext y
  simp only [nodeQ_u, Function.comp_apply, torus_extChart_symm, torus_chart_symm_apply]

variable {L hsq c j}

/-- The glued map `nodeSec_u a` of a point of `O_q`, `a ≠ 0`, is locally `H³` on `S²`. -/
lemma t4m_hloc (p : OQ) (ha : p.1.1 ≠ 0) (y : S2) :
    SobInvHloc 3 (nodeSec_u Neck.stdCutoff p.1.1 (nodeQ_c (c j).q) (saQEta p)) y :=
  sobInv_u_hloc Neck.isCutoff_stdCutoff ha (saQCore_half p) _ (saQEta_spec p).2.2.2 y

variable (L hsq c j)

open Classical in
/-- **The lift `ξ_p`**: for `a ≠ 0` the element of `H^{3,δ₀}(S², E)` represented by
`φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹`; `0` over `a = 0`. -/
def t4mXi (p : OQ) : (secSc As δs h0s hmonos) 0 :=
  if h : p.1.1 = 0 then 0 else t4mSec As (t4m_hloc p h)

variable {L hsq As δs h0s hmonos c j}

/-- **The section of `ξ_p` is `φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹`.** -/
theorem t4mXi_eta (p : OQ) (ha : p.1.1 ≠ 0) :
    torusEta (t4mXi L hsq As δs h0s hmonos c j p) =
      nodeSec_u Neck.stdCutoff p.1.1 (nodeQ_c (c j).q) (saQEta p) := by
  unfold t4mXi
  rw [dif_neg ha]
  exact t4mSec_eta _

variable (L hsq As δs h0s hmonos c j)

/-- **(M0) The lift**: `π ∘ ξ_p = u_p` for every `p ∈ O_q` with `a ≠ 0`. -/
theorem t4m_lift (p : OQ) (ha : p.1.1 ≠ 0) :
    torusPi L ∘ torusEta (t4mXi L hsq As δs h0s hmonos c j p) =
      nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p) := by
  rw [t4mXi_eta p ha, t4m_nodeQ_u]
  rfl

/-- **(M0) for `T4gNodeSmScLoc`**: a choice of lifts with `π ∘ ξ_p = u_p` over `a ≠ 0`. -/
theorem t4m_exists_lift :
    ∃ ξ : OQ → (secSc As δs h0s hmonos) 0, ∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p) :=
  ⟨t4mXi L hsq As δs h0s hmonos c j, t4m_lift L hsq As δs h0s hmonos c j⟩

end Lift

end GWMemoir
