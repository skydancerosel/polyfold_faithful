import GWMemoir.P1CornerUnif
import GWMemoir.P1TripEv
import GWMemoir.P1Ev

/-!
# The evaluation maps on the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps `ev_i(S, j, M, D, u) = u(z_i)` are sc-smooth), on the corner charts of
`M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerUnif`): the chain `chain3` of a main sphere `A` and two ghosts
`B`, `C`, the gluing parameters `(a₁, a₂)` at the nodes `A ∼ B` and `B ∼ C`, the four domain
types `00`, `01`, `10`, `11`, and the uniformizer `p1CornerUnif` on `O_C = p1cuO C β r`.

The three marked points `z_k ∈ B`, `z_i, z_j ∈ C` lie on the ghosts, off the necks.  At
`a₁ ≠ 0` or `a₂ ≠ 0` they lie in the cores of the glued surfaces, where the glued maps are
`M_κ ∘ exp_{c.fold}(η_x)` read at the corresponding points of `chain3`
(`GWMemoir.p1CMap10_core`, `p1CMap01_core`, `p1CMap11_core`).  So for every point
`q = ((a₁, a₂), x)` of the chart the values at the marked points are those of the nodal map:
`ev_l(q) = M_κ(ex(c.fold(y_l), η_x(y_l)))`, `y_l` the marked point of `chain3` with label `l`.
They depend on `x` only, through the evaluation of the sections at fixed points
(`GWMemoir.p1teEv`, as for `p1teFix` at `D₁₂₃`), followed by a `C^∞` map.

## Main statements

* `p1cev_retract_clm`, **`p1cev_retract_comp`**: on the M-polyfold `saUPolyR` of an sc-smooth
  retract `O`, a continuous linear map into a finite-dimensional space, followed by a `C^∞` map
  into a finite-dimensional manifold, is sc-smooth (charts of the constant sc-structure,
  Corollary 1.2.5 of the 2021 book on every level).
* `p1cevPt τ l` (the point of `chain3` with label `l`), `p1cevLin` (`q ↦ (η_x(y_l))_l`, continuous
  linear), `p1cevG` (`w ↦ (M_κ(ex(c.fold(y_l), w_l)))_l`, `C^∞`: `contMDiff_p1cevG`);
  **`p1cEv C κ τ q`** `= p1cevG κ τ (p1cevLin C τ q)`; `p1cEv_zero`: at `x = 0` the values are
  `M_κ(c.fold(y_l))`.
* **`p1cEv_isScSmooth`**: `q ↦ p1cEv C κ τ q` is sc-smooth from the M-polyfold `p1cuPoly` of
  `O_C` into `(S²)³` (`powMPolyfold`).
* **`p1cEv_marked_00`**, **`p1cEv_marked_01`**, **`p1cEv_marked_10`**, **`p1cEv_marked_11`**: on
  each domain type the object `p1CObjF hR hβ q τ` takes the values `p1cEv C κ τ q` at its three
  marked points; **`p1cEv_marked`**: for every point of `p1coO C r`.
* **`p1CornerUnif_ev`**, **`p1CornerUnif_ev_isScSmoothMap`**: `ev ∘ Ψ = p1cEv` on the
  uniformizer `p1CornerUnif`, which is therefore sc-smooth into `(S²)³` (the corner-chart part
  of `GWMemoir.Evaluation_ScSmooth`).
* **`p1cEv_exists_chart`**, **`p1cEv_witness`**: the chart of `p1corner_exists_chart` with
  these statements for every `κ`, cut-off `β` and labelling `τ`; the instance at `p1Std`, the
  standard cut-off and `τ = 1`.

## Hypotheses

`hL : C.L = p1NLoc` (the local addition of the chart; it keeps the values of the ghost
components off `-e₂`, `p1cgAvoid_loc`, so the marked points stay in the cores), and the
hypotheses `h1`, `hR`, `hD` of `p1CornerUnif`.  All hold for the chart and radius of
`p1corner_exists_chart` (`p1cEv_exists_chart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Maps from the M-polyfold of a retract into a finite-dimensional manifold -/

section Retract

variable {W : ScBanach} {C O : Set (W 0)} (hO : IsScRetract W C O) (o₀ : O)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A continuous linear map into a finite-dimensional space is sc-smooth** on all of `W`
(on level `l` it is the continuous linear map `T ∘ ι_l`). -/
theorem p1cev_clm_isScSmooth (T : W 0 →L[ℝ] V) :
    IsScSmooth (E := W) (F := ScBanach.const V) univ T := by
  refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text (isScDomain_univ _) fun l => ?_
  exact (T.comp (W.toBase l)).contDiff.contDiffOn

variable (V) in
/-- `V` as an M-polyfold (the constant sc-structure, the chart `id`). -/
abbrev p1cevVPoly : MPolyfold V := manifoldMPolyfold 𝓘(ℝ, V) V (Homeomorph.refl V)

/-- **On the M-polyfold of a retract, a continuous linear map into `V` is sc-smooth.** -/
theorem p1cev_retract_clm (T : W 0 →L[ℝ] V) :
    (saUPolyR hO o₀).IsScSmoothMap (p1cevVPoly V) fun z => T z.down.1 := by
  have hc : Continuous fun z : ULift.{1} O => T z.down.1 :=
    T.continuous.comp (continuous_subtype_val.comp continuous_uliftDown)
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hc.continuousOn fun x _ => ?_
  set ψ := manifoldChart 𝓘(ℝ, V) (Homeomorph.refl V) (chartAt V (T x.down.1)) with hψ
  have hsrc : ∀ v : V, v ∈ ψ.source := fun v => by
    rw [hψ, manifoldChart_source, chartAt_self_eq]
    exact mem_univ _
  have hψa : ∀ v : V, ψ v = v := fun v => by
    change (chartAt V (T x.down.1)).extend 𝓘(ℝ, V) v = v
    rw [chartAt_self_eq]
    rfl
  have himg : (saURetractChart hO o₀) '' univ = O := by
    ext w
    constructor
    · rintro ⟨z, -, rfl⟩; exact z.down.2
    · intro hw; exact ⟨ULift.up ⟨w, hw⟩, mem_univ _, rfl⟩
  refine ⟨saURetractChart hO o₀, ψ, univ, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, isOpen_univ, mem_univ _,
    fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun z _ => hsrc _, ?_⟩
  rw [himg]
  have hO' := hO
  obtain ⟨R, hR⟩ := hO'
  refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun y _ => ψ.mapsTo_model _ (hsrc _), R, hR, ?_⟩
  refine ((p1cev_clm_isScSmooth T).comp R.isScDomain (isScDomain_univ _) R.isScSmooth
    (mapsTo_univ _ _)).congr R.isScDomain fun y hy => ?_
  have hRy : R y ∈ O := hR ▸ R.apply_mem_retract hy
  classical
  change T (R y) = ψ (T ((if h : R y ∈ O then ULift.up.{1} (⟨R y, h⟩ : O) else ULift.up o₀).down.1))
  rw [dif_pos hRy, hψa]

variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M')

/-- **On the M-polyfold of a retract, a continuous linear map into `V` followed by a `C^∞` map
into a finite-dimensional manifold is sc-smooth.** -/
theorem p1cev_retract_comp (T : W 0 →L[ℝ] V) {G : V → X'}
    (hG : ContMDiff 𝓘(ℝ, V) I' ∞ (h' ∘ G)) :
    (saUPolyR hO o₀).IsScSmoothMap (manifoldMPolyfold I' M' h') fun z => G (T z.down.1) :=
  (p1ev_isScSmoothMap_of_contMDiff (Homeomorph.refl V) h' (f := G) hG).comp
    (p1cev_retract_clm hO o₀ T)

end Retract

/-! ## 2. The evaluation on the corner chart -/

/-- `v ↦ ex(q, v)` for the local addition `p1NLoc` is `C^∞` into `S²`. -/
theorem p1cev_contMDiff_ex (q : S2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun v : E2 => p1NLoc.ex ⟨q, v⟩ := by
  have hmem : ∀ v, p1teLocE q v ∈ Metric.sphere (0 : E3) 1 := fun v => by
    rw [p1teLocE_eq]; exact (p1NLoc.ex ⟨q, v⟩).2
  have h := ContMDiff.codRestrict_sphere (n := 2) (I := 𝓘(ℝ, E2)) (m := ∞)
    (contDiff_p1teLocE q).contMDiff hmem
  have e : (fun v : E2 => p1NLoc.ex ⟨q, v⟩) = Set.codRestrict (p1teLocE q) _ hmem :=
    funext fun v => Subtype.ext (p1teLocE_eq q v).symm
  rw [e]
  exact h

/-- **The point of `chain3` with label `l`** (`σ₁, σ₂` forgotten, labels `p1cdLab τ`). -/
def p1cevPt (τ : Equiv.Perm (Fin 3)) (l : Fin 3) : chain3.X.S := chain3.X.marked (p1cdLab τ l)

/-- **The values at the marked points of a map `exp(w)`**:
`w ↦ (M_κ(ex(c.fold(y_l), w_l)))_l`. -/
def p1cevG (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (w : Fin 3 → E2) : Fin 3 → S2 :=
  fun l => p1Mob κ (p1NLoc.ex ⟨ntCentre3.fold (p1cevPt τ l), w l⟩)

/-- **`p1cevG` is `C^∞`** from `(ℝ²)³` into `(S²)³`. -/
theorem contMDiff_p1cevG (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) (powModel E2 3) ∞ (p1cevG κ τ) := by
  refine p1ev_contMDiff_pi fun l => ?_
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w l :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) l).contDiff.contMDiff
  exact (contMDiff_p1Mob_left κ).comp
    ((p1cev_contMDiff_ex (ntCentre3.fold (p1cevPt τ l))).comp hp)

section Ev

variable (C : NTChart chain3 ntCentre3)

/-- **The linear part**: `q = ((a₁, a₂), x) ↦ (η_x(y_l))_l`, a continuous linear map. -/
def p1cevLin (τ : Equiv.Perm (Fin 3)) : (parDom (ℂ × ℂ) (ntEuSc C)) 0 →L[ℝ] (Fin 3 → E2) :=
  ContinuousLinearMap.pi fun l =>
    (p1teEv C (p1cevPt τ l)).comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) ((ntEuSc C) 0))

/-- **The evaluation at the three marked points on the corner chart**:
`q = ((a₁, a₂), x) ↦ (M_κ(ex(c.fold(y_l), η_x(y_l))))_l`. -/
def p1cEv (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :
    Fin 3 → S2 :=
  p1cevG κ τ (p1cevLin C τ q)

lemma p1cEv_apply (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0)
    (l : Fin 3) :
    p1cEv C κ τ q l =
      p1Mob κ (p1NLoc.ex ⟨ntCentre3.fold (p1cevPt τ l), p1teSec C q.2 (p1cevPt τ l)⟩) :=
  rfl

/-- **At `x = 0` the values are `M_κ(c.fold(y_l))`.** -/
theorem p1cEv_zero (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) (a : ℂ × ℂ) (l : Fin 3) :
    p1cEv C κ τ ((a, 0) : (ℂ × ℂ) × (ntEuSc C) 0) l = p1Mob κ (ntCentre3.fold (p1cevPt τ l)) := by
  change p1Mob κ (p1NLoc.ex ⟨_, p1teEv C (p1cevPt τ l) 0⟩) = _
  rw [map_zero]
  exact congrArg (p1Mob κ) (p1NLoc.ex_zero _)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {r : ℝ} (hr : 0 < r)

/-- **The evaluation is sc-smooth on `O_C`**: `q ↦ p1cEv C κ τ q` from the M-polyfold
`p1cuPoly` of `O_C` into `(S²)³`. -/
theorem p1cEv_isScSmooth (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) :
    (p1cuPoly C hβ hr).IsScSmoothMap (powMPolyfold E2 S2 3)
      fun z => (ULift.up (p1cEv C κ τ z.down.1) : ULift.{1} (Fin 3 → S2)) :=
  p1cev_retract_comp (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr) Homeomorph.ulift
    (p1cevLin C τ) (G := fun w => ULift.up (p1cevG κ τ w)) (contMDiff_p1cevG κ τ)

end Ev

/-! ## 3. The values at the marked points of the four domain types -/

section Marked

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {κ : p1Conf3}

/-- `η_x = p1teSec C x`: both are the continuous section represented by `x`. -/
lemma p1cev_eta (x : (ntEuSc C) 0) : ntocEta C x = p1teSec C x :=
  (p1teSec_eq C (ntocEta_spec C x).1 (ntocEta_spec C x).2.2.1).symm

include hL in
/-- **`p1cEv` is the nodal map `M_κ ∘ exp_{c.fold}(η_x)` at the marked points of `chain3`.** -/
lemma p1cEv_eq_map00 (τ : Equiv.Perm (Fin 3)) (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) (l : Fin 3) :
    p1cEv C κ τ q l = p1CMap00 C.L κ (ntocEta C q.2) (p1cevPt τ l) := by
  rw [p1cEv_apply, p1cev_eta]
  unfold p1CMap00 ntExp
  rw [hL]

include hL in
/-- The ghost components of `exp_{c.fold}(η)` avoid `-e₂`. -/
lemma p1cev_avoid (η : Section E2 chain3.X) :
    P1cgAvoid (1 / 2) (ntExp ntCentre3 C.L η) := by
  rw [hL]; exact p1cgAvoid_loc η

/-- The labels: `chain3Lab` sends `0, 1, 2` to `z_i = 3`, `z_j = 4`, `z_k = 2`. -/
lemma p1cev_lab (m : Fin 3) : chain3Lab m = ![3, 4, 2] m := rfl

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hL hβ in
/-- **Type `10` at the marked points**: the glued map takes the values of the nodal map. -/
lemma p1cev_core10 {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) (η : Section E2 chain3.X)
    (m : Fin 3) :
    p1CMap10 C.L κ β a₁ η (p1cdZ10 (nodeSa_c a₁) (chain3Lab m)) =
      p1CMap00 C.L κ η (chain3.X.marked (chain3Lab m)) := by
  obtain ⟨-, hB, hC⟩ := p1CMap10_core C.L κ hβ ha0 ha η
  have hav := p1cev_avoid hL η
  fin_cases m
  · exact hC (pt 0)
  · exact hC (pt 1)
  · have h := hB (pt 0) p1cd_not_disc_pt0 (hav.ghost 1 (by decide) (pt 0))
    rw [(p1cd10_nodeTwo a₁).2.2.1] at h
    exact h

lemma p1cev_not_disc_flip0 : ¬ nodeSa_disc (rotS ntFlip (pt 0)) := by
  rw [p1cd_flip_pt0]; exact p1cd_not_disc_pt0

lemma p1cev_not_disc_flip2 : ¬ nodeSa_disc (rotS ntFlip (pt 2)) := by
  rw [p1cd_flip_pt2]; exact nodeSa_not_disc_neg

include hL hβ in
/-- **Type `01` at the marked points**: the glued map takes the values of the nodal map. -/
lemma p1cev_core01 {a₂ : ℂ} (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) (η : Section E2 chain3.X)
    (m : Fin 3) :
    p1CMap01 C.L κ β a₂ η (p1cdZ01 (nodeSa_c a₂) (chain3Lab m)) =
      p1CMap00 C.L κ η (chain3.X.marked (chain3Lab m)) := by
  obtain ⟨-, hB, hC⟩ := p1CMap01_core C.L κ hβ ha0 ha η
  have hav := p1cev_avoid hL η
  have hg := p1cd01_ghost a₂ p1cev_not_disc_flip0 p1cev_not_disc_flip2
  fin_cases m
  · have h := hC (pt 0) p1cd_not_disc_pt0 (hav.ghost 2 (by decide) (pt 0))
    rw [hg.2.2.1] at h
    exact h
  · have h := hC (pt 1) p1cd_not_disc_pt1 (hav.ghost 2 (by decide) (pt 1))
    rw [hg.2.2.2] at h
    exact h
  · have h := hB (rotS ntFlip (pt 0)) p1cev_not_disc_flip0
    rw [hg.1, p1cg_flip_flip] at h
    exact h

include hL hβ in
/-- **Type `11` at the marked points**: the glued map takes the values of the nodal map. -/
lemma p1cev_core11 {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) (η : Section E2 chain3.X) (m : Fin 3) :
    p1CMap11 C.L κ β a₁ a₂ η (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (chain3Lab m)) =
      p1CMap00 C.L κ η (chain3.X.marked (chain3Lab m)) := by
  obtain ⟨-, hB, hC⟩ := p1CMap11_core C.L κ hβ ha0₁ ha₁ ha0₂ ha₂ η
  have hav := p1cev_avoid hL η
  have hg := p1cd11_nodeTwo a₁ a₂
  fin_cases m
  · have h := hC (pt 0) p1cd_not_disc_pt0 (hav.ghost 2 (by decide) (pt 0))
    rw [hg.2.2.2.1] at h
    exact h
  · have h := hC (pt 1) p1cd_not_disc_pt1 (hav.ghost 2 (by decide) (pt 1))
    rw [hg.2.2.2.2] at h
    exact h
  · have h := hB (pt 0) p1cd_not_disc_pt0 p1cd_sig_pt0_gt (hav.ghost 1 (by decide) (pt 0))
    rw [hg.2.2.1] at h
    exact h

variable {r : ℝ} (hR : P1coRad C κ r) (q : p1coO C r) (τ : Equiv.Perm (Fin 3))

/-- The values of the forgetful object at its marked points are those of the five-pointed
object at the labels `p1cdLab τ`. -/
lemma p1cev_objF (l : Fin 3) :
    (p1CObjF hR hβ q τ).u ((p1CObjF hR hβ q τ).dom.marked l) =
      (p1CObj hR hβ q).u ((p1CObj hR hβ q).dom.marked (p1cdLab τ l)) :=
  rfl

include hL in
/-- **Type `00`**: over `a₁ = a₂ = 0` the object takes the values `p1cEv` at its marked
points. -/
theorem p1cEv_marked_00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) (l : Fin 3) :
    (p1CObjF hR hβ q τ).u ((p1CObjF hR hβ q τ).dom.marked l) = p1cEv C κ τ q.1 l := by
  rw [p1cev_objF, p1CObj_of_00 hR hβ q h₁ h₂, p1cEv_eq_map00 hL]
  rfl

include hL in
/-- **Type `01`**: over `a₁ = 0 ≠ a₂` the object takes the values `p1cEv` at its marked points
(they lie in the cores of the glued second sphere). -/
theorem p1cEv_marked_01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) (l : Fin 3) :
    (p1CObjF hR hβ q τ).u ((p1CObjF hR hβ q τ).dom.marked l) = p1cEv C κ τ q.1 l := by
  rw [p1cev_objF, p1CObj_of_01 hR hβ q h₁ h₂, p1cEv_eq_map00 hL]
  exact p1cev_core01 hL hβ h₂ (p1co_half₂ q) _ (τ l)

include hL in
/-- **Type `10`**: over `a₁ ≠ 0 = a₂` the object takes the values `p1cEv` at its marked points
(`z_k` lies in the core of `B` in the glued first sphere). -/
theorem p1cEv_marked_10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) (l : Fin 3) :
    (p1CObjF hR hβ q τ).u ((p1CObjF hR hβ q τ).dom.marked l) = p1cEv C κ τ q.1 l := by
  rw [p1cev_objF, p1CObj_of_10 hR hβ q h₁ h₂, p1cEv_eq_map00 hL]
  exact p1cev_core10 hL hβ h₁ (p1co_half₁ q) _ (τ l)

include hL in
/-- **Type `11`**: over `a₁, a₂ ≠ 0` the object takes the values `p1cEv` at its marked points
(they lie in the cores of `B` and `C` in the glued sphere). -/
theorem p1cEv_marked_11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (l : Fin 3) :
    (p1CObjF hR hβ q τ).u ((p1CObjF hR hβ q τ).dom.marked l) = p1cEv C κ τ q.1 l := by
  rw [p1cev_objF, p1CObj_of_11 hR hβ q h₁ h₂, p1cEv_eq_map00 hL]
  exact p1cev_core11 hL hβ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) _ (τ l)

include hL in
/-- **The values at the marked points of every object of the corner chart are `p1cEv`.** -/
theorem p1cEv_marked (l : Fin 3) :
    (p1CObjF hR hβ q τ).u ((p1CObjF hR hβ q τ).dom.marked l) = p1cEv C κ τ q.1 l := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · exact p1cEv_marked_00 hL hβ hR q τ h₁ h₂ l
    · exact p1cEv_marked_01 hL hβ hR q τ h₁ h₂ l
  · by_cases h₂ : q.1.1.2 = 0
    · exact p1cEv_marked_10 hL hβ hR q τ h₁ h₂ l
    · exact p1cEv_marked_11 hL hβ hR q τ h₁ h₂ l

end Marked

/-! ## 4. On the uniformizer -/

section Unif

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))

/-- **`ev ∘ Ψ = p1cEv` on the uniformizer of the corner chart.** -/
theorem p1CornerUnif_ev (z : (p1CornerUnif C h1 hL hβ hR hD τ).O) :
    (ULift.up fun i => ((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.u
        (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.dom.marked i) :
      ULift.{1} (Fin 3 → S2)) = ULift.up (p1cEv C κ τ z.down.1) := by
  exact congrArg ULift.up (funext fun i => p1cEv_marked hL hβ hR (p1cuPt z.down) τ i)

/-- **`ev ∘ Ψ` is sc-smooth on the uniformizer of the corner chart** (memoir p. 9), into
`(S²)³`: the corner-chart part of `GWMemoir.Evaluation_ScSmooth`. -/
theorem p1CornerUnif_ev_isScSmoothMap :
    (p1CornerUnif C h1 hL hβ hR hD τ).P.IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
      (ULift.up fun i => ((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.u
        (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.dom.marked i) :
        ULift.{1} (Fin 3 → S2)) := by
  have e : (fun z : (p1CornerUnif C h1 hL hβ hR hD τ).O =>
      (ULift.up fun i => ((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.u
        (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.dom.marked i) :
        ULift.{1} (Fin 3 → S2))) = fun z => ULift.up (p1cEv C κ τ z.down.1) :=
    funext (p1CornerUnif_ev C h1 hL hβ hR hD τ)
  rw [e]
  exact p1cEv_isScSmooth C hβ hR.pos κ τ

end Unif

/-! ## 5. The chart and a witness -/

/-- **The evaluation on the corner chart of `p1corner_exists_chart`**: a chart on the chain at
`ntCentre3` with `s₀ = 1` and `C.L = p1NLoc`, and for every `κ` and cut-off `β` a radius
`r ≤ ntIdxRad C` with `P1coRad C κ r` and `P1csgRad C r`, such that for every labelling `τ`,
on the uniformizer `p1CornerUnif`, `ev ∘ Ψ = p1cEv` and `ev ∘ Ψ` is sc-smooth into `(S²)³`. -/
theorem p1cEv_exists_chart :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc),
      ∀ (κ : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r, r ≤ ntIdxRad C ntNodeDiscs_centre3 ∧
        ∃ (hR : P1coRad C κ r) (hD : P1csgRad C r), ∀ τ : Equiv.Perm (Fin 3),
          (∀ z : (p1CornerUnif C h1 hL hβ hR hD τ).O,
            (ULift.up fun i => ((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.u
                (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.dom.marked i) :
              ULift.{1} (Fin 3 → S2)) = ULift.up (p1cEv C κ τ z.down.1)) ∧
          (p1CornerUnif C h1 hL hβ hR hD τ).P.IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
            (ULift.up fun i => ((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.u
              (((p1CornerUnif C h1 hL hβ hR hD τ).obj z).1.dom.marked i) :
              ULift.{1} (Fin 3 → S2)) := by
  obtain ⟨C, h1, hL, -, -, -, -, -, -, H⟩ := p1corner_exists_chart
  refine ⟨C, h1, hL, fun κ β hβ => ?_⟩
  obtain ⟨r, hr, hR, hD, -⟩ := H κ hβ
  exact ⟨r, hr, hR, hD, fun τ => ⟨p1CornerUnif_ev C h1 hL hβ hR hD τ,
    p1CornerUnif_ev_isScSmoothMap C h1 hL hβ hR hD τ⟩⟩

/-- **Witness at the standard configuration**: the chart of `p1cEv_exists_chart` with
`κ = p1Std`, the standard cut-off and `τ = 1`; `ev ∘ Ψ` is sc-smooth on the uniformizer, equal
to `p1cEv`, and at the centre it takes the values `M_κ(c.fold(y_l))`. -/
theorem p1cEv_witness :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (r : ℝ)
      (hR : P1coRad C p1Std r) (hD : P1csgRad C r),
      (p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD 1).P.IsScSmoothMap
          (powMPolyfold E2 S2 3) (fun z =>
            (ULift.up fun i => ((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD 1).obj z).1.u
              (((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD 1).obj z).1.dom.marked i) :
              ULift.{1} (Fin 3 → S2))) ∧
      ∀ l : Fin 3,
        ((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD 1).obj
            (ULift.up (p1cuO0 C Neck.isCutoff_stdCutoff hR.pos))).1.u
          (((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD 1).obj
            (ULift.up (p1cuO0 C Neck.isCutoff_stdCutoff hR.pos))).1.dom.marked l) =
          p1Mob p1Std (ntCentre3.fold (p1cevPt 1 l)) := by
  obtain ⟨C, h1, hL, H⟩ := p1cEv_exists_chart
  obtain ⟨r, -, hR, hD, H'⟩ := H p1Std Neck.isCutoff_stdCutoff
  obtain ⟨he, hs⟩ := H' 1
  refine ⟨C, h1, hL, r, hR, hD, hs, fun l => ?_⟩
  have e := congrArg (fun w : ULift.{1} (Fin 3 → S2) => w.down l)
    (he (ULift.up (p1cuO0 C Neck.isCutoff_stdCutoff hR.pos)))
  refine e.trans ?_
  exact p1cEv_zero C p1Std 1 0 l

end GWMemoir
