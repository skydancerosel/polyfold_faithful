import SFT.Perturbation.EndBlindCutoffFun
import SFT.Perturbation.DiscField
import SFT.Building.BuildingInvariants

/-!
# Functions with the angles and the parameters `r`, at buildings of height one

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

A function with the local form `F((r', e^{-2πiϑ'}, (ã', v')), ũ')` in a chart `X'` (`HasExtForm`) depends on `r'` and on the angles, which are not functions of the domain and of the map on the core if `r' = 0`.
Let `X` be a chart whose centre has no interfaces, isomorphic to `Ψ'(p₀')`.  Then all `r'_m` are positive near `p₀'`, and they are visible on the core: `φ(r'_m)` is the difference of the average levels at the anchors of the floors
`m + 1` and `m`, up to a constant.  A floor carries one shift for all its components, so this holds also if the building is not connected.  The angles are the directions of the gluing parameters, which are not `0`.
So the function has the local form `F((ã, v), ũ)` in `X` (`HasLevelForm`).

* `rOf`, `dirPar`: `r'` and the angles as smooth functions of the average levels and of `(ã', v')`.
* **`Change.exists_pull_ext`**: the change of the chart for functions of `((r', e^{-2πiϑ'}, (ã', v')), ũ')`.
* **`HasExtForm.hasLevelForm`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

variable {X X' : ChartData δ}

/-! ## 1. The parameters `r` and the angles -/

/-- `φ(r_m) = A_{m+1} - λ_{m+1} - (A_m - λ_m)`, solved for `r_m`. -/
def rOf (X' : ChartData δ) (A : Fin (X'.B.top + 1) → ℝ) (j : Fin X'.B.top) : ℝ := (Real.log (Real.exp 1 + ((A j.succ - X'.lam j.succ) - (A j.castSucc - X'.lam j.castSucc))))⁻¹

/-- The domain of `rOf`. -/
def rDom (X' : ChartData δ) : Set (Fin (X'.B.top + 1) → ℝ) := {A | ∀ j : Fin X'.B.top, 1 < Real.exp 1 + ((A j.succ - X'.lam j.succ) - (A j.castSucc - X'.lam j.castSucc))}

theorem isOpen_rDom (X' : ChartData δ) : IsOpen (rDom X') := by
  rw [rDom, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)

theorem contDiffOn_rOf (X' : ChartData δ) : ContDiffOn ℝ ∞ (rOf X') (rDom X') := contDiffOn_pi.2 fun j A hA => by
  have h1 : ContDiffAt ℝ ∞ (fun A : Fin (X'.B.top + 1) → ℝ => Real.exp 1 + ((A j.succ - X'.lam j.succ) - (A j.castSucc - X'.lam j.castSucc))) A :=
    contDiffAt_const.add (((contDiff_apply ℝ ℝ j.succ).contDiffAt.sub contDiffAt_const).sub ((contDiff_apply ℝ ℝ j.castSucc).contDiffAt.sub contDiffAt_const))
  exact ((h1.log (by linarith [hA j])).inv (Real.log_pos (hA j)).ne').contDiffWithinAt

theorem exists_node (z : IfacePair X.B) : ∃ (c : X.I) (y : nodalPts (X.Y c)), inc X.Y c y.1 = z.1.1 ∧ inc X.Y c (partner y).1 = z.1.2 := by
  obtain ⟨c, y, h1, h2⟩ := mem_nodes_sigma.1 z.2.1
  exact ⟨c, y, h1.symm, h2.symm⟩

/-- The gluing constant at an interface pair, as a function of the parameters `(ã, v)`. -/
def constPar (z : IfacePair X.B) (b : ParOf X) : ℂ := gluingConst ((b (exists_node z).choose).1 (nodeOf (exists_node z).choose_spec.choose))

theorem contDiff_constPar (z : IfacePair X.B) : ContDiff ℝ ∞ (constPar z) :=
  contDiff_gluingConst.comp ((contDiff_apply ℝ ℂ _).comp (contDiff_fst.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).Param) (exists_node z).choose).contDiff))

/-- **The angle at an interface pair which is glued is the direction of the gluing parameter.** -/
theorem dirOf_eq_constPar {p : X.Sp 0} (hp : p ∈ X.O) (z : IfacePair X.B) (h0 : p.1.1 (ifaceIdx X.hB z) ≠ 0) :
    constPar z (X.𝓕.famPar p) ≠ 0 ∧ dirOf z p = ((‖constPar z (X.𝓕.famPar p)‖⁻¹ : ℝ) : ℂ) * constPar z (X.𝓕.famPar p) := by
  have h1 := (exists_node z).choose_spec.choose_spec
  have h2 : constPar z (X.𝓕.famPar p) = (gluePar p.1 (exists_node z).choose).at' (exists_node z).choose_spec.choose := by
    rw [gluePar_at (mem_glueDom hp)]
    refine congrArg gluingConst ?_
    change glPar p.1 (Sym2.map (Sigma.mk _) (nodeOf _).1) = _
    rw [nodeOf_eq]; rfl
  revert h1 h2
  generalize constPar z (X.𝓕.famPar p) = w
  generalize (exists_node z).choose_spec.choose = y
  generalize (exists_node z).choose = c at y ⊢
  rintro ⟨e1, e2⟩ rfl
  obtain ⟨⟨u, v⟩, hz⟩ := z
  obtain rfl : inc X.Y c y.1 = u := e1
  obtain rfl : inc X.Y c (partner y).1 = v := e2
  have h3 : (gluePar p.1 c).at' y ≠ 0 := fun h => h0 (((admissible_gluePar (mem_glueDom hp)).iface _ _ hz (ifaceIdx X.hB ⟨_, hz⟩) rfl).1 ((MultiPar.at_mk _ y).trans h))
  refine ⟨h3, ?_⟩
  have h4 := gluePar_dir (mem_glueDom hp) (c := c) (y := y) hz
  have h5 : ifaceDir p.1 c y = dirOf ⟨_, hz⟩ p := by rw [ifaceDir, dif_pos hz]; rfl
  have h6 : ((‖(gluePar p.1 c).at' y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h3)
  rw [h5] at h4
  rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ h6]
  exact h4.symm

/-- The parameters `(r', e^{-2πiϑ'}, (ã', v'))` from the average levels and `(ã', v')`. -/
def extOf (X' : ChartData δ) (b : ParOf X' × (Fin (X'.B.top + 1) → ℝ)) : ExtPar X' := (rOf X' b.2, fun z => ((‖constPar z b.1‖⁻¹ : ℝ) : ℂ) * constPar z b.1, b.1)

/-- The domain of `extOf`. -/
def extDom (X' : ChartData δ) : Set (ParOf X' × (Fin (X'.B.top + 1) → ℝ)) := {b | b.2 ∈ rDom X' ∧ ∀ z, constPar z b.1 ≠ 0}

theorem isOpen_extDom (X' : ChartData δ) : IsOpen (extDom X') := by
  have h : extDom X' = (Prod.snd ⁻¹' rDom X') ∩ ⋂ z, {b : ParOf X' × (Fin (X'.B.top + 1) → ℝ) | constPar z b.1 ≠ 0} := by ext b; simp [extDom]
  rw [h]
  refine ((isOpen_rDom X').preimage continuous_snd).inter ?_
  exact isOpen_iInter_of_finite fun z => isOpen_ne_fun ((contDiff_constPar z).continuous.comp continuous_fst) continuous_const

theorem contDiffOn_extOf (X' : ChartData δ) : ContDiffOn ℝ ∞ (extOf X') (extDom X') := by
  refine ContDiffOn.prodMk ((contDiffOn_rOf X').comp contDiffOn_snd fun b hb => hb.1) (ContDiffOn.prodMk (contDiffOn_pi.2 fun z b hb => ?_) contDiffOn_fst)
  have h1 : ContDiffAt ℝ ∞ (fun b : ParOf X' × (Fin (X'.B.top + 1) → ℝ) => constPar z b.1) b := ((contDiff_constPar z).comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun b : ParOf X' × (Fin (X'.B.top + 1) → ℝ) => ‖constPar z b.1‖⁻¹) b := (h1.norm ℝ (hb.2 z)).inv (norm_ne_zero_iff.2 (hb.2 z))
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp b h2).mul h1).contDiffWithinAt

/-! ## 2. The change of the chart -/

namespace Change

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)

/-- **The average levels at the anchors of `X'`**, if the centre of `X` has one floor. -/
theorem eventually_avg (htop : X.B.top = 0) {C' : Set X'.Srf.S} {θ : C.Par → X'.Srf.S → X.Srf.S} {V : Set C.Par} {K₀ : Set X.Srf.S} (hV : IsOpen V) (hb : C.b₀ ∈ V) (hK₀ : Core X K₀)
    (hθ : ∀ b ∈ V, ∀ x ∈ C' ∪ anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ j, C.D.mean X'.A (p, C.M.x p) j = C.avg θ (C.parAt p) (uOf p) j + gluedShift p.1.1 0 := by
  have : Subsingleton (Fin (X.B.top + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
  filter_upwards [visible_center hK₀, C.tendsto_parAt.eventually (hV.mem_nhds hb), C.eventually_iso] with p a1 a2 a3 hp j
  obtain ⟨b1, b2, hq, -⟩ := a3 hp
  have a1 := a1 hp
  have hθ := hθ _ a2
  have hc : ((X'.A.Υ j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty _))
  have h1 : ∀ υ ∈ X'.A.Υ j, (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 = (uOf p (θ (C.parAt p) υ)).1 + gluedShift p.1.1 0 := fun υ hυ => by
    obtain ⟨e1, e2⟩ := hθ υ (Or.inr (mem_iUnion.2 ⟨_, hυ⟩))
    have e4 : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e (preC C.D.e υ), preQ C.D.e υ⟩ (θ (C.parAt p) υ) := by rw [pre_eq]; exact e1
    rw [C.oldVal_eq' b2 a1 e2 e4, Subsingleton.elim (flo X.hB _) 0]; rfl
  have h2 : C.D.mean X'.A (p, C.M.x p) j = ((X'.A.Υ j).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ j, (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 := rfl
  rw [h2, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]; rfl

/-- **The parameters `(r', e^{-2πiϑ'}, (ã', v'))` of `f(p)`** from the average levels and `(ã', v')`, if the centre of `X` has one floor. -/
theorem eventually_extPar (htop : X.B.top = 0) {C' : Set X'.Srf.S} {θ : C.Par → X'.Srf.S → X.Srf.S} {V : Set C.Par} {K₀ : Set X.Srf.S} (hV : IsOpen V) (hb : C.b₀ ∈ V) (hK₀ : Core X K₀)
    (hθ : ∀ b ∈ V, ∀ x ∈ C' ∪ anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → (C.newPar (C.parAt p), C.avg θ (C.parAt p) (uOf p)) ∈ extDom X' ∧ extPar (C.f p) = extOf X' (C.newPar (C.parAt p), C.avg θ (C.parAt p) (uOf p)) := by
  have : IsEmpty (Fin X.B.top) := by rw [htop]; infer_instance
  filter_upwards [C.eventually_avg htop hV hb hK₀ hθ, C.eventually_iso, C.eventually_famPar] with p a1 a2 a3 hp
  obtain ⟨b1, b2, hq, -⟩ := a2 hp
  have a1 := a1 hp
  have a3 := a3 hp
  have hr := r_nonneg hp
  have hm : ∀ j, ifaceMatch X.center.1.1 p₀'.1.1 j = none := fun j => by
    rcases h : ifaceMatch X.center.1.1 p₀'.1.1 j with _ | l
    · rfl
    · exact isEmptyElim l
  have hW := C.tr.sub b1
  have hlev : ∀ j : Fin X'.B.top, C.M.lev X'.lam p j.succ - C.M.lev X'.lam p j.castSucc =
      (C.avg θ (C.parAt p) (uOf p) j.succ - X'.lam j.succ) - (C.avg θ (C.parAt p) (uOf p) j.castSucc - X'.lam j.castSucc) := fun j => by
    simp only [MovedPoints.lev]
    rw [a1, a1]; ring
  have hreq : (C.f p).1.1 = rOf X' (C.avg θ (C.parAt p) (uOf p)) := by
    rw [C.tr.r_eq p b1 hr]
    funext j
    rw [C.M.newR_of_none X'.lam (hm j), hlev]; rfl
  have hpos : ∀ j, (C.f p).1.1 j ≠ 0 := fun j => by
    rw [C.tr.r_eq p b1 hr]; exact (C.T.newR_pos_of_none hW (hm j)).ne'
  have hdir := fun z => dirOf_eq_constPar hq z (hpos _)
  rw [a3] at hdir
  refine ⟨⟨fun j => ?_, fun z => (hdir z).1⟩, Prod.ext hreq (Prod.ext (funext fun z => (hdir z).2) a3)⟩
  have := C.T.dom_none p hW j (hm j)
  rwa [hlev] at this

/-- **Functions of `((r', e^{-2πiϑ'}, (ã', v')), ũ')` in another chart**, at a building with one floor: `F'` at `f(p)` is a function `F((ã(p), v), ũ)` which satisfies `LevelSmoothOn` in the chart `X`. -/
theorem exists_pull_ext (htop : X.B.top = 0) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K' : Set X'.Srf.S} (hK' : Core X' K') (hv : Visible X' K' p₀') {𝒰' : Set (ExtPar X' × CoreMap X')}
    {F' : ExtPar X' → CoreMap X' → W} (hF : LevelSmoothOn K' 𝒰' F') (hm : (extPar p₀', uOf p₀') ∈ 𝒰') :
    ∃ (K : Set X.Srf.S) (𝒰 : Set (ParOf X × CoreMap X)) (F : ParOf X → CoreMap X → W), Core X K ∧ LevelSmoothOn K 𝒰 F ∧
      ∀ᶠ p in 𝓝 X.center, p ∈ X.O → (X.𝓕.famPar p, uOf p) ∈ 𝒰 ∧ F' (extPar (C.f p)) (uOf (C.f p)) = F (X.𝓕.famPar p) (uOf p) := by
  have hdom : ∀ x ∈ K' ∪ anchorSet X', x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) := fun x hx => hx.elim (fun hx => (hv.self_of_nhds hp' x hx).1) (anchorSet_dom hp' x)
  obtain ⟨θ, V, K₀, hV, hbV, hK₀, hfl, hθ⟩ := C.exists_coreLift (hK'.union (core_anchorSet X')) hdom
  obtain ⟨V₁, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 ((hV.eventually_mem hbV).and C.eventually_contDiffAt_newPar)
  obtain ⟨K₁, 𝒰₁, Ξ, hK₁, hΞ, hx⟩ := C.exists_moved
  set K := K₁ ∪ K₀ with hKd
  have hKc : Core X K := hK₁.union hK₀
  have hΞ' : LevelSmoothOn K 𝒰₁ Ξ := hΞ.superset subset_union_left
  -- the averages
  have hυ : ∀ j, ∀ υ ∈ X'.A.Υ j, υ ∈ K' ∪ anchorSet X' := fun j υ h => Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hA : LevelSmoothOn (B := C.Par) K {q | q.1 ∈ V₁} fun b u => C.avg θ b u := by
    refine LevelSmoothOn.pi (isDom_par v2) fun j => LevelSmoothOn.mul ((levelSmoothOn_const _).mono (isDom_par v2) fun _ _ => mem_univ _) (LevelSmoothOn.sum _ (isDom_par v2) fun υ h => ?_)
    refine (levelSmoothOn_eval v2 (x := fun b => θ b υ) (fun b hb => ?_) fun b hb => Or.inr (hθ b (v1 hb).1 υ (hυ j υ h)).2.2.1).clm_comp (ContinuousLinearMap.fst ℝ ℝ (RN X.N))
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × X'.Srf.S => θ z.1 z.2) (f := fun b => (b, υ)) b (hθ b (v1 hb).1 υ (hυ j υ h)).1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hAΞ := hA.subst hΞ'
  have hζ := (hΞ'.mono hAΞ.dom fun _ h => h.1).prodMk hAΞ
  -- the composition
  let B₂ : Type := ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))
  let π : B₂ → C.Par := fun b => (b.1, b.2.1)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let e : B₂ → ParOf X' × (Fin (X'.B.top + 1) → ℝ) := fun b => (C.newPar (π b), b.2.2)
  have hO₁ : IsOpen (π ⁻¹' V₁) := v2.preimage hπ.continuous
  have he : ContDiffOn ℝ ∞ e (π ⁻¹' V₁) := fun b hb => ((ContDiffAt.comp b (v1 hb).2 hπ.contDiffAt).prodMk (contDiff_snd.comp contDiff_snd).contDiffAt).contDiffWithinAt
  have hO₂ : IsOpen (π ⁻¹' V₁ ∩ e ⁻¹' extDom X') := he.continuousOn.isOpen_inter_preimage hO₁ (isOpen_extDom X')
  have hG := hF.comp_map (K' := K) hO₂ (c := fun b => extOf X' (e b)) ((contDiffOn_extOf X').comp (he.mono inter_subset_left) fun b hb => hb.2) (θ := fun b x => θ (π b) x)
    (fun b hb x hx => ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × X'.Srf.S => θ z.1 z.2) (f := fun z : B₂ × X'.Srf.S => (π z.1, z.2)) (b, x)
      (hθ (π b) (v1 hb.1).1 x (Or.inl hx)).1 ((ContMDiffAt.comp (I' := 𝓘(ℝ, B₂)) (b, x) hπ.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd))
    (fun b hb x hx => Or.inr (hθ (π b) (v1 hb.1).1 x (Or.inl hx)).2.2.1) (q := C.valMap) (fun b _ x _ w => C.contMDiffAt_valMap (b, (x, w)))
  have hfin := hG.subst hζ
  refine ⟨K, _, _, hKc, hfin, ?_⟩
  have hV' : ∀ b ∈ V₁, ∀ x ∈ K' ∪ anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧ X.B.floor (θ b x) = X.B.floor (θ C.b₀ x) := fun b hb x hx => (hθ b (v1 hb).1 x hx).2
  have hdom' : ∀ᶠ q in 𝓝 p₀', (extPar q, uOf q) ∈ 𝒰' := hF.dom.isOpen (isFam_extPar 0 hK'.2 (p := p₀') (mem_glueDom hp').1) hm
  filter_upwards [hx, C.tendsto_parAt.eventually (v2.mem_nhds v3), C.eventually_uOf hK' hv v2 v3 hK₀ hfl hV', C.eventually_extPar htop v2 v3 hK₀ fun b hb x hx => ⟨(hV' b hb x hx).1, (hV' b hb x hx).2.1⟩,
    eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hdom')] with p a1 a2 a3 a4 a5 hp
  have e1 : C.parAt p = (X.𝓕.famPar p, Ξ (X.𝓕.famPar p) (uOf p)) := Prod.ext rfl a1.2
  have a5 := a5 hp
  rw [e1] at a2 a3
  obtain ⟨a4, a4'⟩ := a4 hp
  rw [e1] at a4 a4'
  rw [a4'] at a5
  have e2 : EqOn (uOf (C.f p)) (C.newU θ (X.𝓕.famPar p, Ξ (X.𝓕.famPar p) (uOf p)) (uOf p)) K' := a3 hp
  have m1 := hF.dom.congr a5 e2
  refine ⟨⟨⟨a1.1, a2⟩, ⟨a2, a4⟩, m1⟩, ?_⟩
  rw [a4']
  exact hF.eq_of_eqOn a5 e2

end Change

/-- **Functions with the angles and `r'` have the local form `F((ã, v), ũ)` at the buildings with one floor.**  Let `χ` be invariant on `V`, and `χ(Ψ'(p')) = f(p')` near `p₀'`, where `f` has the local form `HasExtForm`.
If the centre of `X` is isomorphic to `Ψ'(p₀')` and has no interfaces, then `HasLevelForm X X.center χ`. -/
theorem _root_.SFT.ChartData.HasExtForm.hasLevelForm {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀) (htop : X.B.top = 0) {f : X'.Space → ℝ} (h : HasExtForm p₀' f) {V : Set (Building H 3 (δ.δ 0).δ)} {χ : Building H 3 (δ.δ 0).δ → ℝ}
    (hχ : ∀ α β, Nonempty (Building.Iso α β) → α ∈ V → χ β = χ α) (hV : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, X.glued p hp ∈ V)
    (hf : ∀ᶠ p in 𝓝 p₀', ∀ hp : p ∈ X'.O, χ (X'.glued p hp) = f (ULift.up ⟨p, hp⟩)) : HasLevelForm X X.center χ := by
  obtain ⟨K', 𝒰', F', hK', hv', hl', hm', hr⟩ := h
  obtain ⟨K₁, 𝒰₁, F₁, a1, a2, a3⟩ := C.exists_pull_ext htop hK' hv' hl' hm'
  refine ⟨K₁, 𝒰₁, F₁, a1, visible_center a1, a2, (a3.self_of_nhds X.center_mem).1, ?_⟩
  filter_upwards [C.eventually_iso, a3, hV, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hr), eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hf)] with p e1 e2 e4 e5 e6 hp
  obtain ⟨-, -, hq, Ψ, -⟩ := e1 hp
  exact (hχ _ _ ⟨Ψ⟩ (e4 hp)).symm.trans ((e6 hp hq).trans ((e5 hp hq).trans (e2 hp).2))

end SFT.Perturbation
