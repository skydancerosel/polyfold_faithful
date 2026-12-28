import SFT.Orientation.GermShiftDg
import SFT.Orientation.GermPath
import SFT.Orientation.CentreZ
import SFT.Invariance.FacePathSection
import SFT.Invariance.GermStab
import SFT.Hamiltonian.ConstVarTools
import SFT.Hamiltonian.ConstVarValue
import SFT.Hamiltonian.FaceBlockChart

/-!
# The values over the trivial cylinders at the centre of a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3; HWZ, *Polyfold and Fredholm Theory* (2021), Sections 6.5 and 6.6.

`F` is a system of compatible charts at `x`, `G` a domain of its germ, and `K_x` the fibre at `x`. The building over `x` need not be a solution; it is required that the form of `∂̄_J̃` is `0` on its trivial cylinders (`FaceSetup.CylHol`).

* `PartGerm.form_of_shift`: a vector of the fibre over `x` with given restrictions and values along a germ seen from `u₀ = 0`, read in the charts of the given germ.
* `FaceSetup.evF_of_resb`: a form whose restriction to a part is `0` has the value `0` at the points of the part.
* `FaceSetup.evF_of_val`: a vector of `K_x` with the values `0` under the `Λ_z` has the value `0` over the trivial cylinders.
* **`FaceSetup.evF_of_dY`**: a vector of `K_x` whose values under the `Λ_z` are the derivatives of the values of `∂̄_J̃` in a direction has, over the trivial cylinders, the values of the derivative of the section in this direction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

section Gen

universe u

namespace Polyfold
open StrongBundle StrongRetr MPolyfold SBLocalization

variable {A : SEP.{u}} {x₀ : A.X.PObj.Level 1} {B : Type} {xb₀ : B → A.X.PObj.Level 1} {Y : Type} {G₀ : Y → ScBanach} (𝔤₀ : VarGerm A x₀ xb₀ G₀) {f : A.Obj → A.W}

/-- **A form over `x` with given values along a germ seen from `u₀ = 0`**, read in the charts of the given germ. If the restrictions to the parts are `0` and the values are the derivatives of the values of `f` in the direction `w`, this holds for the given germ and one direction `w₁`. -/
theorem SBLocalization.PartGerm.form_of_shift {x : A.X.PObj.Level 1} {xb : B → A.X.PObj.Level 1} {u₀ : 𝔤₀.V 0} {hu : u₀ ∈ 𝔤₀.U} {h₀ : u₀ ∈ 𝔤₀.V.smooth} {hx : A.X.PObj.levelVal 1 x = 𝔤₀.pt u₀} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) = 𝔤₀.ptb b u₀} {hr} {𝔤 : PartGerm A f x xb G₀}
    (e : 𝔤.toVarGerm = 𝔤₀.shift hu h₀ hx hxb hr) (h0 : u₀ = 0) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hm : A.X.PObj.levelVal 1 x ∈ 𝔤₀.c.φ.source) (hyb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (w : 𝔤.V 0) (hw : ∀ b, 𝔤.dgb hyb b w = 0)
    (κ : ↥(𝔤.point hys).K) (hκ : ∀ y, 𝔤.val hys y κ = 𝔤.dY f y w) (hb : ∀ b, 𝔤.res hys hyb b κ = 0) :
    ∃ w₁ : 𝔤₀.V 0, (((𝔤.point hys).transferT (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys) (𝔤.dg hys w) : ↥(chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).T) : (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).c.φ.model.E 0) = scDeriv 𝔤₀.U 𝔤₀.g 0 w₁ ∧
      (∀ b, scDeriv 𝔤₀.U (𝔤₀.gb b) 0 w₁ = 0) ∧
      (∀ b, 𝔤₀.n b 0 ((𝔤.point hys).transferK (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys) κ).1 = 0) ∧
      ∀ y, 𝔤₀.nY y 0 ((𝔤.point hys).transferK (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys) κ).1 = 𝔤₀.dY f y w₁ := by
  obtain ⟨𝔤, n1, n2, n3⟩ := 𝔤
  subst e
  subst h0
  have hk : (((𝔤₀.shift hu h₀ hx hxb hr).point hys).transferK (chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys) κ).1 = κ.1 := congrArg Subtype.val ((chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).transferK_self_apply _)
  refine ⟨w, ?_, fun b => ?_, fun b => ?_, fun y => ?_⟩
  · refine (congrArg Subtype.val ((chartPtOf 𝔤₀.c 𝔤₀.isChart hm hys).transferT_self_apply _)).trans ?_
    exact DFunLike.congr_fun (scDeriv_zero_add 𝔤₀.U 𝔤₀.g) w
  · exact (DFunLike.congr_fun (scDeriv_zero_add 𝔤₀.U (𝔤₀.gb b)) w).symm.trans (congrArg Subtype.val (hw b))
  · refine (congrArg (𝔤₀.n b 0) hk).trans ((congrArg (fun u => 𝔤₀.n b u κ.1) (zero_add (0 : 𝔤₀.V 0))).symm.trans (congrArg Subtype.val (hb b)))
  · refine (congrArg (𝔤₀.nY y 0) hk).trans ((congrArg (fun u => 𝔤₀.nY y u κ.1) (zero_add (0 : 𝔤₀.V 0))).symm.trans ((hκ y).trans ?_))
    exact DFunLike.congr_fun (scDeriv_zero_add 𝔤₀.U (fun u => 𝔤₀.nY y u (𝔤₀.c.principal f (𝔤₀.g u)))) w

/-- The values of a section along a germ are sc-smooth. -/
theorem SBLocalization.VarGerm.isScSmooth_value (hf : A.B.IsScSmoothSection f) (y : Y) : IsScSmooth (E := 𝔤₀.V) (F := G₀ y) 𝔤₀.U (fun u => 𝔤₀.nY y u (𝔤₀.c.principal f (𝔤₀.g u))) := by
  have hUr := relOpen_univ 𝔤₀.isOpen
  refine isScSmooth_linear_comp 𝔤₀.isOpen (𝔤₀.smooth_nY y) ((IsScSmooth.comp hUr.isScDomain 𝔤₀.c.relOpen.isScDomain (isScSmooth_principal_comp_r hf 𝔤₀.isChart) 𝔤₀.smooth_g fun u hu => mem_U_of_mem_O 𝔤₀.c.isRetraction (𝔤₀.c.r_image ▸ 𝔤₀.maps_g hu)).congr hUr.isScDomain fun u hu => ?_)
  exact congrArg (𝔤₀.c.principal f) (StrongRetr.r_eq_self 𝔤₀.c.isRetraction (𝔤₀.c.r_image ▸ 𝔤₀.maps_g hu))

end Polyfold
end Gen

namespace SFT
open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace FaceSetup

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}
  {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-- **A form whose restriction to a part is `0`** has the value `0` at the points of this part. -/
theorem evF_of_resb (b : 𝒥) {ξ : F.X.Fm 0} (h : F.resb b 0 ξ = 0) {y : F.X.Srf.S} (hy : y ∈ range (F.𝔓.e b)) : evF 0 y ξ = 0 := by
  obtain ⟨y', rfl⟩ := hy
  have h1 := (F.𝔮 b).hR.ev_resF (F.𝔓.hC b) F.hB 0 ξ y'
  have h2 : evF 0 y' ((F.𝔮 b).hR.resF (F.𝔓.hC b) F.hB F.N 0 ξ) = 0 := (congrArg (evF 0 y') h).trans (map_zero _)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v', rfl⟩ := (F.𝔓.hR b).emb.tm_surjective y' v
  exact (DFunLike.congr_fun (h1.symm.trans h2) v')

include G in
/-- The form of `∂̄_J̃` of the building at the centre is `0` on the trivial cylinders. -/
theorem crSection_bld (h0 : F.CylHol) {y : F.X.Srf.S} (hy : F.X.B.IsTrivialCyl y) : (bld F.X.hB).crSection δ y = 0 := by
  obtain ⟨Φ, hΦ⟩ := F.X.exists_isoCenter
  have h1 := Building.act_crSection (d := δ) Φ
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := Building.Iso.act_apply_φ Φ ⟨(bld F.X.hB).crSection δ, (bld F.X.hB).crSection_mem⟩ y v
  rw [h1] at h2
  refine h2.symm.trans ?_
  have h3 : (F.X.glued F.X.center F.X.center_mem).crSection δ (Φ.φ.φ y) = 0 := by
    rw [hΦ]; exact crSection_eq_zero_at.2 (holAt_center G h0 y hy)
  exact congrArg (fun T : E2 →L[ℝ] ℝ × E => T (Φ.φ.D y v)) h3

variable {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

set_option maxHeartbeats 1600000 in
/-- **A vector of the fibre at `x` with the values `0` under the `Λ_z`** has the value `0` over the trivial cylinders. -/
theorem evF_of_val (hΛ : F.CylInj Λ) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (k : ↥(F.T.centrePt F.T.mem hys).K) (hk : ∀ z, Λ z (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = 0)
    {y : F.X.Srf.S} (ht : F.B.IsTrivialCyl y) (hy : y ∉ (endSystem δ F.X.hB).pts) : evF 0 y (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = 0 := by
  have hk0 := F.T.mem_fib F.T.mem hys k
  have hp : (F.T.ψ (a.S.A.X.PObj.levelVal 1 x)).down = (⟨F.X.center, F.X.center_mem⟩ : F.X.O) := F.pt_center
  rw [hp] at hk0
  have h1 := hΛ ⟨F.X.center, F.X.center_mem⟩ (fun _ => rfl) (fun _ _ _ => rfl) ⟨_, hk0⟩ hk y ht
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := F.K.fibreEquiv_apply ⟨F.X.center, F.X.center_mem⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) ⟨_, hk0⟩ (mid_centre F.X y hy) v
  refine (congrArg (evF 0 y _) (SFT.Perturbation.Change.chP_center y v).symm).trans (h2.symm.trans ?_)
  have h3 := congrArg (fun T : E2 →L[ℝ] ℝ × E => embC F.X.L.emb J.Jtilde ((F.X.glued F.X.center F.X.center_mem).data.u (ChartData.pr (X := F.X) F.X.center y)) (T (MultiDisks.D F.X.𝓕.𝔅.𝒟 (gluePar F.X.center.1) (F.X.𝓕.agrees_parO F.X.center) y v))) h1
  exact h3.trans (map_zero _)

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

set_option maxHeartbeats 1600000 in
/-- **A vector of the fibre at `x` whose values under the `Λ_z` are the derivatives of the values of `∂̄_J̃`** in a direction `w` has, over the trivial cylinders, the values of the derivative of the section `s` in this direction. The derivative itself need not be in the fibre: `s` is compared with `s + S₀`, where the perturbation `S₀` makes `x` a zero and is `0` over the trivial cylinders. -/
theorem evF_of_dY (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (hc : F.CylHol) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hf : a.S.A.B.IsScFredholmSection a.F) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet)
    (k : ↥(F.T.centrePt F.T.mem hys).K) (w : F.X.Var 0) (hT : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w ∈ (F.T.centrePt F.T.mem hys).T) (hk : ∀ z, (F.germ G Λ).nY z 0 k.1 = (F.germ G Λ).dY a.F z w)
    {y : F.X.Srf.S} (ht : F.B.IsTrivialCyl y) (hy : y ∉ (endSystem δ F.X.hB).pts) :
    evF 0 y (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = evF 0 y (scDeriv (E := F.X.Var) (F := F.X.Fm) F.X.varDom (fun u => F.K.s (F.X.var u)) 0 w) := by
  obtain ⟨γ⟩ := nonempty_openPath F.smooth_v₀ G.isOpen G.zero_mem
  obtain ⟨s⟩ := nonempty_pathSections (G := G) (γ := γ) (Λ := Λ) hbump hf.isScSmooth
  have hsec := hf.isScSmooth.1
  have hq : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_refl _, fun _ => zero_le_one⟩
  have hγ : γ.u ((0 : Fin 1 → ℝ) 0) = 0 := γ.u_zero (le_refl (0 : ℝ))
  have hS := s.hS.pullbackSlice 0
  have hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S 0)) (a.S.A.X.PObj.levelVal 1 x) := by
    have h1 := (eventually_nhdsSet_iff_forall.1 (s.isZeroAt ha hsec) 0 hq).self_of_nhds
    have h2 : pathPt G γ Λ 0 = a.S.A.X.PObj.levelVal 1 x := (congrArg (F.germ G Λ).pt hγ).trans (F.germ G Λ).pt_zero
    exact h2 ▸ h1
  have e1 : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), u ∈ U ∧ evF 0 y (show F.X.Fm 0 from F.T.chart.principal (Polyfold.pullbackSlice s.S 0) (F.X.var u)) = 0 := by
    have h1 := s.eventually_principal hq
    rw [hγ] at h1
    filter_upwards [h1] with u h2
    refine ⟨h2.1, ?_⟩
    have h3 : (F.T.chart.principal a.F (F.X.var 0) : F.X.Fm 0) = F.K.s (F.X.var 0) := F.T.principal_chart ha hsec (G.var_mem G.zero_mem) (G.mem _ G.zero_mem _)
    have h4 : evF 0 y (F.K.s (F.X.var 0)) = 0 := (congrArg (fun u => evF 0 y (F.K.s (F.X.var u))) hγ).symm.trans (evF_path G γ hc ((0 : Fin 1 → ℝ) 0) ht)
    have h5 := F.K.toFormData.evF_gam_eq_zero (G.var_mem h2.1) (F.X.var_r u) hy ht ((congrArg (evF 0 y) h3).trans h4)
    refine (congrArg (evF 0 y) h2.2).trans ((map_neg _ _).trans ?_)
    exact neg_eq_zero.2 h5
  have e2 := s.val_principal ha hsec hV hc hq
  rw [hγ] at e2
  obtain ⟨s1, s0, s2⟩ := stabT_scDeriv hf (F.T.centrePt F.T.mem hys) G.isOpen G.zero_mem G.smooth_g (F.germ G Λ).maps_g (F.germ G Λ).g_zero hS hz w hT
  set k' := (F.T.centrePt F.T.mem hys).stabT hf hS hz ⟨_, hT⟩ with hk'
  have h1 : ∀ z, Λ z (show F.X.Fm 0 from ((k - k').1 : (F.T.centrePt F.T.mem hys).c.F 0)) = 0 := fun z => by
    have h2 := clm_scDeriv_eq (V := F.X.Var) (G := F.X.Fm) (G' := valSp ι) G.isOpen G.zero_mem G.isOpen G.zero_mem s1 ((F.germ G Λ).isScSmooth_value hf.isScSmooth z) (Λ z).hasFDerivAt (ContinuousLinearMap.id ℝ (E2 →L[ℝ] ℝ × (ι → ℝ))).hasFDerivAt (by
      filter_upwards [e2] with u h3
      exact (map_add (Λ z) _ _).trans ((congrArg (_ + ·) (h3 z)).trans (add_zero _))) w
    have h3 : Λ z (show F.X.Fm 0 from (k'.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = Λ z (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) := (congrArg (Λ z) s2).trans (h2.trans (hk z).symm)
    exact (map_sub (Λ z) _ _).trans (sub_eq_zero.2 h3.symm)
  have h2 := evF_of_val Λ hΛ hys (k - k') h1 ht hy
  have h3 : evF 0 y (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)) = evF 0 y (show F.X.Fm 0 from (k'.1 : (F.T.centrePt F.T.mem hys).c.F 0)) := sub_eq_zero.1 ((map_sub (evF 0 y) _ _).symm.trans h2)
  refine h3.trans ((congrArg (evF 0 y) s2).trans ?_)
  refine clm_scDeriv_eq (V := F.X.Var) (G := F.X.Fm) (G' := F.X.Fm) G.isOpen G.zero_mem F.X.isOpen_varDom F.X.zero_mem_varDom s1 (F.K.isScSmooth_var F.smooth_center) (evF 0 y).hasFDerivAt (evF 0 y).hasFDerivAt ?_ w
  filter_upwards [e1] with u h4
  have h5 : (F.T.chart.principal a.F (F.X.var u) : F.X.Fm 0) = F.K.s (F.X.var u) := F.T.principal_chart ha hsec (G.var_mem h4.1) (G.mem _ h4.1 _)
  exact (map_add (evF 0 y) _ _).trans ((congrArg (_ + ·) h4.2).trans ((add_zero _).trans (congrArg (evF 0 y) h5)))

end FaceSetup
end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["form_of_shift", "isScSmooth_value", "evF_of_resb", "crSection_bld", "evF_of_val", "evF_of_dY"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
