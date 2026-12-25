import SFT.Building.ConstraintFunction
import SFT.Building.MapSpaceGroup
import SFT.Building.GluedMapFamily

/-!
# The action of the automorphisms on the parameters `(r, a_D, ũ, v)` (9.4)

* `GluingSystem.smulAll`: the action on the parameters `(a, v)` of all pieces; it extends the action on the parameters of the families.
* `BuildingFamily.fullPar`, `restrPar`: the parameters `a_D` of the nodal pairs inside the floors as parameters of all nodal pairs, with `0` at the interfaces.
* **`BuildingFamily.smulP`**: `g ∗ (r, a_D, ũ, v) = (r, g ∗ a_D, ũ ∘ g⁻¹, g ∗ v)`; `smulP_refl`, `smulP_trans`, `smulP_center`, **`isScSmooth_smulP`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The action on all parameters of the pieces -/

section All

variable {L : Type} {I : Type} [Finite I] {α : I → MarkedSurface L} (S : GluingSystem α)

/-- **The action `(g ∗ o)_{f(c)} = (g_c ∗ a_c, τ(g_c) v_c)`**, for all parameters. -/
def GluingSystem.smulAll (g : MultiAut α) (o : ∀ c, (S.G c).Param) (c' : I) : (S.G c').Param := S.act (g.pieceTo (ParamSystem.perm_symm g c')) (o (g.perm.symm c'))

namespace GluingSystem

variable {S}

theorem smulAll_eq (g : MultiAut α) (o : ∀ c, (S.G c).Param) {c c' : I} (h : g.perm c = c') : S.smulAll g o c' = S.act (g.pieceTo h) (o c) := by
  have h1 : g.perm.symm c' = c := by rw [← h, Equiv.symm_apply_apply]
  have key : ∀ (d : I) (h2 : g.perm d = c') (_ : d = c), S.act (g.pieceTo h2) (o d) = S.act (g.pieceTo h) (o c) := by
    rintro d _ rfl; rfl
  exact key _ (ParamSystem.perm_symm g c') h1

theorem smulAll_one (o : ∀ c, (S.G c).Param) : S.smulAll 1 o = o := funext fun c => by
  have h1 : MultiIso.perm (1 : MultiAut α) c = c := MultiIso.perm_refl c
  refine (smulAll_eq (1 : MultiAut α) o h1).trans ?_
  rw [show MultiIso.pieceTo (1 : MultiAut α) h1 = MarkedSurface.Iso.refl (α c) from MultiIso.pieceTo_refl h1]
  exact S.act_refl _

theorem smulAll_mul (f g : MultiAut α) (o : ∀ c, (S.G c).Param) : S.smulAll (f * g) o = S.smulAll f (S.smulAll g o) := funext fun c'' => by
  obtain ⟨c', h2⟩ := f.perm.surjective c''
  obtain ⟨c, h1⟩ := g.perm.surjective c'
  have h3 : MultiIso.perm (f * g) c = c'' := (MultiIso.perm_trans g f c).trans (by rw [h1, h2])
  refine (smulAll_eq (f * g) o h3).trans (Eq.trans ?_ (smulAll_eq f (S.smulAll g o) h2).symm)
  rw [smulAll_eq g o h1, show MultiIso.pieceTo (f * g) h3 = (g.pieceTo h1).trans (f.pieceTo h2) from MultiIso.pieceTo_trans g f h1 h2 h3]
  exact S.act_trans _ _ _

theorem smulAll_zero (g : MultiAut α) : S.smulAll g 0 = 0 := funext fun _ => S.act_zero _

theorem contDiff_smulAll [Fintype I] (g : MultiAut α) : ContDiff ℝ ∞ (S.smulAll g) :=
  contDiff_pi.2 fun _ => (S.contDiff_act _).comp (contDiff_pi.1 contDiff_id _)

/-- It extends the action on the parameters of the families. -/
theorem smulAll_par {T : ParamSystem S} (g : MultiAut α) (o : T.Par) : (fun c => ((g • o) c).1) = S.smulAll g fun c => (o c).1 := rfl

end GluingSystem

end All

/-! ## 2. The parameters of the nodal pairs inside the floors -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

theorem FloorNode.exists_node (p : FloorNode B) : ∃ (c : I) (e : (Y c).nodes), Sym2.map (Sigma.mk c) e.1 = p.1 := by
  obtain ⟨p, hp, -⟩ := p
  induction p using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 hp
    exact ⟨c, ⟨_, pair_mem x⟩, rfl⟩

theorem node_unique {c c' : I} {e : (Y c).nodes} {e' : (Y c').nodes} (h : Sym2.map (fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) e.1 = Sym2.map (fun y : (Y c').S => (⟨c', y⟩ : (NodedSurface.sigma Y).S)) e'.1) :
    (⟨c, e⟩ : Σ c, (Y c).nodes) = ⟨c', e'⟩ := by
  obtain ⟨x, rfl⟩ := exists_nodeOf e
  have h1 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ Sym2.map (fun y : (Y c').S => (⟨c', y⟩ : (NodedSurface.sigma Y).S)) e'.1 := h ▸ Sym2.mem_map.2 ⟨_, mem_nodeOf x, rfl⟩
  obtain ⟨y, -, h2⟩ := Sym2.mem_map.1 h1
  obtain rfl : c' = c := congrArg Sigma.fst h2
  exact congrArg (Sigma.mk c') (Subtype.ext (Sym2.map.injective (sigma_mk_injective (β := fun c => (Y c).S)) h))

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P F₀)

open Classical in
/-- The parameters of all nodal pairs, `0` at the interfaces. -/
def fullPar (a : (FloorNode B → ℂ) × 𝓕.DefPar) (c : I) : (𝓕.S.G c).Param :=
  (fun e => if h : Sym2.map (Sigma.mk c) e.1 ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ Sym2.map (Sigma.mk c) e.1, y ∉ B.punct then a.1 ⟨_, h⟩ else 0, a.2 c)

/-- The parameters of the nodal pairs inside the floors. -/
def restrPar (o : ∀ c, (𝓕.S.G c).Param) : (FloorNode B → ℂ) × 𝓕.DefPar := (fun p => (o p.exists_node.choose).1 p.exists_node.choose_spec.choose, fun c => (o c).2)

theorem restrPar_apply (o : ∀ c, (𝓕.S.G c).Param) {c : I} {e : (Y c).nodes} (h) : (𝓕.restrPar o).1 ⟨Sym2.map (Sigma.mk c) e.1, h⟩ = (o c).1 e := by
  set p : FloorNode B := ⟨Sym2.map (Sigma.mk c) e.1, h⟩
  have h1 : (⟨_, p.exists_node.choose_spec.choose⟩ : Σ c, (Y c).nodes) = ⟨c, e⟩ := node_unique p.exists_node.choose_spec.choose_spec
  exact congrArg (fun q : Σ c, (Y c).nodes => (o q.1).1 q.2) h1

theorem restrPar_fullPar (a : (FloorNode B → ℂ) × 𝓕.DefPar) : 𝓕.restrPar (𝓕.fullPar a) = a := by
  refine Prod.ext (funext fun p => ?_) rfl
  obtain ⟨p, hp⟩ := p
  obtain ⟨c, e, rfl⟩ := FloorNode.exists_node ⟨p, hp⟩
  exact (𝓕.restrPar_apply _ hp).trans (dif_pos hp)

/-- The parameters which are `0` at the interfaces. -/
def IsFloorPar (o : ∀ c, (𝓕.S.G c).Param) : Prop := ∀ c (x : nodalPts (Y c)), (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct → (o c).1 (nodeOf x) = 0

theorem isFloorPar_fullPar (a : (FloorNode B → ℂ) × 𝓕.DefPar) : 𝓕.IsFloorPar (𝓕.fullPar a) := fun _ x hx =>
  dif_neg fun h => h.2 _ (Sym2.mem_map.2 ⟨_, mem_nodeOf x, rfl⟩) hx

theorem fullPar_restrPar {o : ∀ c, (𝓕.S.G c).Param} (ho : 𝓕.IsFloorPar o) : 𝓕.fullPar (𝓕.restrPar o) = o := funext fun c => by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases h : Sym2.map (Sigma.mk c) e.1 ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ Sym2.map (Sigma.mk c) e.1, y ∉ B.punct
  · exact (dif_pos h).trans (𝓕.restrPar_apply o h)
  · refine (dif_neg h).trans ?_
    obtain ⟨x, rfl⟩ := exists_nodeOf e
    have h1 : Sym2.map (Sigma.mk c) (nodeOf x).1 = s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) := by rw [nodeOf_eq]; rfl
    rw [h1] at h
    rcases not_and_or.1 h with h | h
    · exact absurd (mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩) h
    · push Not at h
      obtain ⟨y, hy, hp⟩ := h
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact (ho c x hp).symm
      · rw [← nodeOf_partner]; exact (ho c (partner x) hp).symm

variable [T2Space Q]

variable {𝓕} in
theorem IsFloorPar.smulAll {o : ∀ c, (𝓕.S.G c).Param} (ho : 𝓕.IsFloorPar o) (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) :
    𝓕.IsFloorPar (𝓕.S.smulAll (isoMulti f hf) o) := fun c' x' hx' => by
  obtain ⟨c, h⟩ := (isoMulti f hf).perm.surjective c'
  rw [GluingSystem.smulAll_eq (isoMulti f hf) o h]
  set θ := (isoMulti f hf).pieceTo h
  obtain ⟨x, rfl⟩ := nodalMap_surjective θ.1 x'
  refine (mapN_apply θ.1 (o c).1 x).trans ?_
  have h1 : f.φ.φ ⟨c, x.1⟩ = ⟨c', θ.φ x.1⟩ := (isoMulti f hf).app_eq_pieceTo h x.1
  have h2 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct :=
    ((f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).mem_punct _).2 (by rw [h1]; exact hx')
  rw [ho c x h2, mul_zero]

/-! ## 3. The action on the parameters `p` -/

/-- The action on `(a_D, v)`. -/
def smulAV (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (a : (FloorNode B → ℂ) × 𝓕.DefPar) : (FloorNode B → ℂ) × 𝓕.DefPar :=
  𝓕.restrPar (𝓕.S.smulAll (isoMulti f hf) (𝓕.fullPar a))

theorem fullPar_smulAV (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (a : (FloorNode B → ℂ) × 𝓕.DefPar) :
    𝓕.fullPar (𝓕.smulAV f hf a) = 𝓕.S.smulAll (isoMulti f hf) (𝓕.fullPar a) := 𝓕.fullPar_restrPar ((𝓕.isFloorPar_fullPar a).smulAll f hf)

theorem smulAV_refl (h) (a : (FloorNode B → ℂ) × 𝓕.DefPar) : 𝓕.smulAV (Building.Iso.refl (bld hB)) h a = a := by
  rw [smulAV, isoMulti_refl, GluingSystem.smulAll_one, restrPar_fullPar]

theorem smulAV_trans (f g : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (hg : g.φ.φ '' P = P) (hfg : (f.trans g).φ.φ '' P = P) (a : (FloorNode B → ℂ) × 𝓕.DefPar) :
    𝓕.smulAV (f.trans g) hfg a = 𝓕.smulAV g hg (𝓕.smulAV f hf a) := by
  rw [smulAV, isoMulti_trans f g hf hg hfg, GluingSystem.smulAll_mul, smulAV, fullPar_smulAV]

theorem smulAV_zero (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) : 𝓕.smulAV f hf 0 = 0 := by
  have h1 : 𝓕.fullPar 0 = 0 := funext fun c => Prod.ext (funext fun e => by
    simp only [fullPar]
    split_ifs <;> rfl) rfl
  rw [smulAV, h1, GluingSystem.smulAll_zero]; rfl

theorem contDiff_smulAV (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) : ContDiff ℝ ∞ (𝓕.smulAV f hf) := by
  have h1 : ContDiff ℝ ∞ 𝓕.fullPar := contDiff_pi.2 fun c => (contDiff_pi.2 fun e => by
    split_ifs with h
    · exact (contDiff_apply ℝ ℂ _).comp contDiff_fst
    · exact contDiff_const).prodMk ((contDiff_pi.1 contDiff_id c).comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ 𝓕.restrPar := (contDiff_pi.2 fun p => (contDiff_apply ℝ ℂ _).comp (contDiff_fst.comp (contDiff_pi.1 contDiff_id _))).prodMk
    (contDiff_pi.2 fun c => contDiff_snd.comp (contDiff_pi.1 contDiff_id c))
  exact h2.comp ((GluingSystem.contDiff_smulAll _).comp h1)

variable {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀)

/-- **The action `g ∗ (r, a_D, ũ, v) = (r, g ∗ a_D, ũ ∘ g⁻¹, g ∗ v)`** on the parameters (9.4), with the action on the maps of `exists_action`. -/
def smulP (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (p : (𝓕.PSp N hB) 0) : (𝓕.PSp N hB) 0 :=
  ((p.1.1, (𝓕.smulAV f hf (p.1.2.1, p.2)).1, (exists_action 𝓕.𝔅 L h₀).choose f p.1.2.2), (𝓕.smulAV f hf (p.1.2.1, p.2)).2)

theorem smulP_isPullOf (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (p : (𝓕.PSp N hB) 0) :
    IsPullOf f.symm.φ 𝓕.𝔅 𝓕.𝔅 L L (𝓕.smulP h₀ f hf p).1.2.2 p.1.2.2 := (exists_action 𝓕.𝔅 L h₀).choose_spec.2.1 f _

theorem smulP_refl (h) (p : (𝓕.PSp N hB) 0) : 𝓕.smulP h₀ (Building.Iso.refl (bld hB)) h p = p := by
  rw [smulP, smulAV_refl, (exists_action 𝓕.𝔅 L h₀).choose_spec.2.2.2.1]

theorem smulP_trans (f g : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) (hg : g.φ.φ '' P = P) (hfg : (f.trans g).φ.φ '' P = P) (p : (𝓕.PSp N hB) 0) :
    𝓕.smulP h₀ (f.trans g) hfg p = 𝓕.smulP h₀ g hg (𝓕.smulP h₀ f hf p) := by
  rw [smulP, 𝓕.smulAV_trans f g hf hg hfg, (exists_action 𝓕.𝔅 L h₀).choose_spec.2.2.2.2]; rfl

theorem smulP_center (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) : 𝓕.smulP h₀ f hf (𝓕.pZero N hB v₀) = 𝓕.pZero N hB v₀ := by
  have h1 : 𝓕.smulAV f hf ((𝓕.pZero N hB v₀).1.2.1, (𝓕.pZero N hB v₀).2) = 0 := 𝓕.smulAV_zero f hf
  rw [smulP, h1]
  exact congrArg (fun v => (((0, 0, v), 0) : (𝓕.PSp N hB) 0)) ((exists_action 𝓕.𝔅 L h₀).choose_spec.2.2.1 f)

/-- **The action is sc-smooth.** -/
theorem isScSmooth_smulP (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) :
    IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕.PSp N hB) univ (𝓕.smulP h₀ f hf) := by
  have hu := isScDomain_univ (𝓕.PSp N hB)
  have h2 : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const 𝓕.DefPar) univ fun p => p.2 := (Neck.sndSc _ _).isScSmooth hu
  have hr : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (Fin B.top → ℝ)) univ fun p => p.1.1 := ((Neck.fstSc _ _).comp (Neck.fstSc (GSp δ hB N) _)).isScSmooth hu
  have ha : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (FloorNode B → ℂ)) univ fun p => p.1.2.1 := ((Neck.fstSc _ _).comp ((Neck.sndSc _ _).comp (Neck.fstSc (GSp δ hB N) _))).isScSmooth hu
  have hv : IsScSmooth (E := 𝓕.PSp N hB) (F := ZSp δ hB N) univ fun p => p.1.2.2 := ((Neck.sndSc _ _).comp ((Neck.sndSc _ _).comp (Neck.fstSc (GSp δ hB N) _))).isScSmooth hu
  have hav : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ((FloorNode B → ℂ) × 𝓕.DefPar)) univ fun p => (p.1.2.1, p.2) := isScSmooth_pair_const hu ha h2
  have hA := isScSmooth_smooth_comp hav (g := fun a => (𝓕.smulAV f hf a).1) (contDiff_fst.comp (𝓕.contDiff_smulAV f hf))
  have hV := isScSmooth_smooth_comp hav (g := fun a => (𝓕.smulAV f hf a).2) (contDiff_snd.comp (𝓕.contDiff_smulAV f hf))
  have hΘ := IsScSmooth.comp hu (isScDomain_univ _) ((exists_action 𝓕.𝔅 L h₀).choose_spec.1 f) hv (mapsTo_univ _ _)
  exact IsScSmooth.scPair hu (IsScSmooth.scPair hu hr (IsScSmooth.scPair hu hA hΘ)) hV

theorem continuous_smulP (f : Building.Iso (bld hB) (bld hB)) (hf : f.φ.φ '' P = P) : Continuous (𝓕.smulP h₀ f hf) := continuous_of_isScSmooth (𝓕.isScSmooth_smulP h₀ f hf)

end BuildingFamily

end SFT
