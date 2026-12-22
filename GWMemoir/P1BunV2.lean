import GWMemoir.P1BunV1

/-!
# Sections and forms read through a fixed diffeomorphism

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and Lemma 3.17
(pp. 72–74): changes of the parametrization of the domain on the sc-Banach spaces of sections and
of `(0,1)`-forms, for a fixed diffeomorphism `χ` of `S²`.

* `p1bvgMr`: the sc-operator `ζ ↦ T retr ∘ ζ` from the sections with values in `ℝ³` to those of
  `T S²`, on the blocks (**`p1bvgMr_isRep`**);
* **`p1bvg_exists_secOp`**: an sc-operator from the sections over `χ` to those over the identity,
  for two atlases, which maps the representatives of `ξ` to those of `ξ ∘ χ⁻¹`; for the section
  with `ex(χ y, ξ y) = T(y)` this is the section with `ex(z, ξ' z) = T(χ⁻¹ z)`;
* `p1bvg_exists_pull`: the pull-back of forms along `χ` as an sc-operator;
* **`P1BvgOps.pre`**: the operator families of a gluing through `Θ_v ∘ χ⁻¹` from those through
  `Θ_v`; `P1BvtOps.toG`: the families of `GWMemoir.P1BunT39` as families of `GWMemoir.P1BunT45`;
* `p1bvgConf`: the configuration `q` with `M_q = M_p⁻¹ M_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. From `S² × ℝ³` to `T S²` -/

section Mr

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The coefficient of `T retr` on the disc `i`: `χ(p) e_k*(D(φ_z ∘ retr)(y_p) e_l)`. -/
def p1bvgMrc (o : SIx As) (t : SIx (p1nsCst E3 As)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then chiP p *
    crd o.2 (p1bt9cR As o.1 ((0 : ℂ), p) (Module.finBasis ℝ E3 t.2))
  else 0

lemma contDiff_p1bvgMrc (o : SIx As) (t : SIx (p1nsCst E3 As)) :
    ContDiff ℝ ∞ (p1bvgMrc As o t) := by
  unfold p1bvgMrc
  split_ifs
  · exact contDiff_chiP.mul ((contDiff_crd o.2).comp (((p1bt9_contDiff_cR As o.1).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const))
  · exact contDiff_const

lemma tsupport_p1bvgMrc (o : SIx As) (t : SIx (p1nsCst E3 As)) :
    tsupport (p1bvgMrc As o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1bvgMrc
  split_ifs <;> simp [h0]

/-- **`ζ ↦ T retr ∘ ζ`** on the blocks of `sphere3`. -/
def p1bvgMr : ScOperator (blocks (p1nsCst E3 As) δ h0 hmono) (blocks As δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1bvgMrc As) (contDiff_p1bvgMrc As) (tsupport_p1bvgMrc As)

/-- **`p1bvgMr` maps the representatives of `ζ` to those of `T retr ∘ ζ`.** -/
theorem p1bvgMr_isRep {ζ : Section E3 sphere3} {v : (blocks (p1nsCst E3 As) δ h0 hmono) 0}
    (hv : IsRep (A := p1nsCst E3 As) ζ v) :
    IsRep (A := As) (fun y => retrD y (ζ y)) (p1bvgMr As δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsMul (A := p1nsCst E3 As) (A' := As) (p1bvgMrc As)
    (contDiff_p1bvgMrc As) (tsupport_p1bvgMrc As) v (i, k),
    ae_all_iff.2 fun t : SIx (p1nsCst E3 As) => hv.1 t.1 t.2] with p h1 h2
  change (H.val ((p1nsMul δ h0 hmono (p1bvgMrc As) (contDiff_p1bvgMrc As)
    (tsupport_p1bvgMrc As) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [h1]
  simp only [discBlock] at h2
  simp only [h2]
  have e : ∀ t : SIx (p1nsCst E3 As), p1bvgMrc As (i, k) t p *
      discRep (p1nsCst E3 As) t.1 t.2 ζ p =
      if i.val = t.1.val then chiP p * crd k (p1bt9cR As i ((0 : ℂ), p)
        (Module.finBasis ℝ E3 t.2)) * discRep (p1nsCst E3 As) t.1 t.2 ζ p else 0 := fun t => by
    unfold p1bvgMrc; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  refine (p1ns_sum_diag (n := As.nd) (m := Module.finrank ℝ E3) i
    (fun t : Fin As.nd × Fin (Module.finrank ℝ E3) => chiP p * crd k (p1bt9cR As i ((0 : ℂ), p)
      (Module.finBasis ℝ E3 t.2)) * discRep (p1nsCst E3 As) t.1 t.2 ζ p)).trans ?_
  rw [p1nse_discRep_id]
  simp only [p1nse_discRep_cst]
  set z : S2 := As.center i
  set x : S2 := p1nsDp z (As.ε i) p with hx
  have e1 : ∀ l, chiP p * crd k (p1bt9cR As i ((0 : ℂ), p) (Module.finBasis ℝ E3 l)) *
      (discCut p * crd l (ζ x)) =
      discCut p * (crd k (p1bt9cR As i ((0 : ℂ), p) (Module.finBasis ℝ E3 l)) *
        crd l (ζ x)) := fun l => by
    have := discCut_mul_chiP p
    calc _ = (discCut p * chiP p) * (crd k (p1bt9cR As i ((0 : ℂ), p) (Module.finBasis ℝ E3 l)) *
          crd l (ζ x)) := by ring
      _ = _ := by rw [this]
  simp only [e1, ← Finset.mul_sum]
  erw [p1ns_sum_crd]
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E2) z).source := p1nsDp_mem_source z _ p
  have e2 : p1bt9cR As i ((0 : ℂ), p) (ζ x) =
      tangentCoordChange 𝓘(ℝ, E2) x z x (retrD x (ζ x)) := p1bt9_fderiv_fR z x hxs (ζ x)
  rw [e2]

end Mr

/-! ## 2. The section operator -/

/-- **The change of the parametrization by `χ⁻¹`**, from the sections over `χ` to those over the
identity, for two atlases. -/
theorem p1bvg_exists_secOp (χ : S2D) {As : SectionAtlas (E := E2) sphere3 ncMU}
    (hDu : DiscsInChartsAt (χ : S2 → S2) As) (A' : SectionAtlas (E := E2) sphere3 ncMU)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ T : ScOperator (blocks (reAtlasD (χ : S2 → S2) As hDu) δ h0 hmono) (blocks A' δ h0 hmono),
      ∀ (w : S2 → S2) (v : (blocks (reAtlasD (χ : S2 → S2) As hDu) δ h0 hmono) 0),
        IsRep (A := reAtlasD (χ : S2 → S2) As hDu) (p1g6Eta χ w) v →
        IsRep (A := A') (p1g6Eta ncMU fun z => w (χ.symm z)) (T 0 v) := by
  have hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun _ : sphere3.S => (0 : E3)) := contMDiff_const
  obtain ⟨T₁, h₁⟩ := exists_secTransferComp (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) (p1nsCst E3 As) χ.symm δ h0 hmono
  obtain ⟨T₂, h₂⟩ := exists_secTransfer (X := sphere3) rfl sphere3_chartsOnto hc
    (p1nsCst E3 A') (p1nsCst E3 As) (fun _ _ _ => mem_extChartAt_source _) δ h0 hmono
  refine ⟨(p1bvgMr A' δ h0 hmono).comp (T₂.comp (T₁.comp
    (p1g29Mi χ.contMDiff As hDu δ h0 hmono))), fun w v hv => ?_⟩
  have h := p1bvgMr_isRep A' δ h0 hmono (h₂ _ _ (h₁ _ _
    (p1g29Mi_isRep χ.contMDiff As hDu δ h0 hmono hv)))
  have e : (fun y : S2 => retrD y (((fun y : S2 => incD (χ y) (p1g6Eta χ w y)) ∘ χ.symm) y)) =
      p1g6Eta ncMU fun z => w (χ.symm z) := funext fun y => by
    change retrD y (incD (χ (χ.symm y)) (ncM_exInv (χ (χ.symm y)) (w (χ.symm y)))) =
      ncM_exInv y (w (χ.symm y))
    rw [χ.apply_symm_apply, retrD_incD]
  exact (congrArg (fun r => IsRep (A := A') r _) e).mp h

/-! ## 3. Forms -/

/-- **The pull-back along `χ` as an sc-operator** of the forms with values in a fixed space. -/
theorem p1bvg_exists_pull {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {q : E} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (χ : S2D)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ F : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
      ∀ (ξ : Form E sphere3) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
        IsFormRep (A := A) (zwPull χ ξ) (F 0 v) := by
  obtain ⟨B, -, hB, F, -, h⟩ := p1bv_pullFam (ContinuousLinearMap.id ℝ ℂ) A δ h0 hmono
    isOpen_univ (N := fun _ => χ) (Nf := fun q => χ q.2)
    (fun _ _ y => (χ.contMDiff.comp contMDiff_snd).contMDiffAt) (fun _ _ _ => rfl)
    (v₀ := (0 : ℂ)) (mem_univ _)
  exact ⟨F 0, fun ξ v hv => h 0 hB ξ v hv⟩

section Pre

variable {As : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach} {Rp : Form E2 X → Y 0 → Prop}
  {An : Form E2 X → Prop} {a : V → ℂ} {Θ : V → S2D} {dn : V → Form E2 X → Form E2 twoSpheres}
  {up : V → Form E2 twoSpheres → Form E2 X} {v₀ : V}

/-- `χ` is holomorphic. -/
def P1BvgHol (χ : S2D) : Prop := ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ y).comp (jStdMap y) =
  (jStdMap (χ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ y)

/-- **The operator families for `Θ_v ∘ χ⁻¹`** from those for `Θ_v`. -/
theorem P1BvgOps.pre (χ : S2D) (hχ : P1BvgHol χ)
    (O : P1BvgOps (As := As) δs h0s hmonos Y Rp An a Θ dn up v₀) :
    ∃ O' : P1BvgOps (As := As) δs h0s hmonos Y Rp An a (fun v => χ.symm.trans (Θ v)) dn up v₀,
      O'.B = O.B := by
  obtain ⟨S₂, hS₂⟩ := p1bvg_exists_pull (p1nsCst E2 As) χ.symm δs h0s hmonos
  obtain ⟨S₃, hS₃⟩ := p1bvg_exists_pull (p1nsCst E3 As) χ.symm δs h0s hmonos
  obtain ⟨R₂, hR₂⟩ := p1bvg_exists_pull (p1nsCst E2 As) χ δs h0s hmonos
  obtain ⟨R₃, hR₃⟩ := p1bvg_exists_pull (p1nsCst E3 As) χ δs h0s hmonos
  have hi : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (v : V) (ξ : Form E sphere3), zwPull (χ.symm.trans (Θ v)).symm ξ =
        zwPull (Θ v).symm (zwPull χ ξ) := fun v ξ => zwPull_trans (Θ v).symm χ ξ
  exact ⟨{
    B := O.B
    open_B := O.open_B
    mem := O.mem
    In := fun v => S₃.comp (O.In v)
    Hq := fun v => S₂.comp (O.Hq v)
    Us := fun v => (O.Us v).comp R₂
    Ex := fun v => (O.Ex v).comp R₃
    hIn := fun n => IsScFam.comp O.open_B (isScFam_const n _ S₃) (O.hIn n)
    hHq := fun n => IsScFam.comp O.open_B (isScFam_const n _ S₂) (O.hHq n)
    hUs := fun n => IsScFam.comp O.open_B (O.hUs n) (isScFam_const n _ R₂)
    hEx := fun n => IsScFam.comp O.open_B (O.hEx n) (isScFam_const n _ R₃)
    rIn := fun v hv F x hF hx => by
      have h := hS₃ _ _ (O.rIn v hv F x hF hx)
      rw [← zwPull_trans] at h
      exact h
    rHq := fun v hv F x hF hx => by
      have h := hS₂ _ _ (O.rHq v hv F x hF hx)
      rw [p1bvtHat, ← zwPull_trans] at h
      exact h
    rUs := fun v hv φ x hφ hx => by
      have h := O.rUs v hv _ _ (p1bvt_pull_anti hχ hφ) (hR₂ φ x hx)
      rw [p1bvtSpl, ← hi] at h
      exact h
    rEx := fun v hv ζ x hζ hx => by
      rw [hi] at hζ ⊢
      exact O.rEx v hv _ _ hζ (hR₃ ζ x hx) }, rfl⟩

end Pre

section ToG

variable (C : NTChart sphTree2 ntCentre2) {As : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {a : V → ℂ} {Θ : V → S2D} {v₀ : V}

/-- The representatives of the fibre of the node chart. -/
abbrev p1bvgRpN (F : Form E2 sphTree2.X) (w : (ntFib C) 0) : Prop :=
  IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1

/-- **The operator families `P1BvtOps` as families `P1BvgOps`** with source the fibre of the node
chart. -/
theorem P1BvtOps.toG (O : P1BvtOps C (As := As) δs h0s hmonos a Θ v₀) :
    ∃ O' : P1BvgOps (X := sphTree2.X) (As := As) δs h0s hmonos (ntFib C) (p1bvgRpN C)
      (IsAntiOff jStd sphTree2.X ntCentre2.fold) a Θ (fun _ F => F) (fun _ F => F) v₀,
      O'.B = O.B := by
  obtain ⟨In, hIn⟩ := p1bv_exists_in As δs h0s hmonos C
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C
  obtain ⟨Ex, hEx⟩ := p1bv_exists_ext As δs h0s hmonos C
  have hD0 : DiscsInCharts (p1nsCst E2 As) := fun _ _ _ => mem_extChartAt_source _
  have hFs0 : FormsDense p1bvJ0 (p1nsCst E2 As) δs h0s hmonos :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_const p1bvJ0 _ hD0 δs h0s hmonos
  obtain ⟨P₀, hP₀⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_const
    p1bvJ0 (p1nsCst E2 As) hD0 δs h0s hmonos hFs0
  let Rr : V → ScOperator (fibreSc p1bvJ0 (p1nsCst E2 As) δs h0s hmonos hFs0)
      (fibreSc p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono (p1bv_cst_dense C)) :=
    famCodRestrict (p1bv_cst_dense C) fun a => (O.Ra a).comp (p1ncbIncl hFs0)
  have hRrm : ∀ a ∈ O.B, ∀ x : (fibreSc p1bvJ0 (p1nsCst E2 As) δs h0s hmonos hFs0) 0,
      ((O.Ra a).comp (p1ncbIncl hFs0)) 0 x ∈ fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono :=
    fun a ha x => O.mRa a ha x.1 x.2
  have hRr : ∀ n, IsScFam n V _ _ O.B Rr := fun n => by
    refine IsScFam.codRestrict (p1bv_cst_dense C) O.open_B hRrm ?_
    have h := (O.hRa n).sandwich (ScOperator.id _) (p1ncbIncl hFs0)
    exact h
  exact ⟨{
    B := O.B
    open_B := O.open_B
    mem := O.mem
    In := fun v => (O.Th v).comp In
    Hq := fun v => (O.Fa v).comp Dn
    Us := fun v => Up.comp ((Rr v).comp P₀)
    Ex := fun v => Ex.comp (O.Ti v)
    hIn := fun n => IsScFam.comp O.open_B (O.hTh n) (isScFam_const n _ In)
    hHq := fun n => IsScFam.comp O.open_B (O.hFa n) (isScFam_const n _ Dn)
    hUs := fun n => IsScFam.comp O.open_B (isScFam_const n _ Up)
      (IsScFam.comp O.open_B (hRr n) (isScFam_const n _ P₀))
    hEx := fun n => IsScFam.comp O.open_B (isScFam_const n _ Ex) (O.hTi n)
    rIn := fun v hv F x _ hx => O.rTh v hv _ _ (hIn F x hx)
    rHq := fun v hv F x hF hx => O.rFa v hv _ _ (p1bvQf_anti hF) (hDn F x hx)
    rUs := fun v hv φ x hφ hx => by
      have hm2 := formsSub_le p1bvJ0 (p1nsCst E2 As) δs h0s hmonos ⟨_, hφ, hx⟩
      have hR : (Rr v 0 (P₀ 0 x)).1 = O.Ra v 0 x := by
        have h := famCodRestrict_apply (p1bv_cst_dense C)
          (T := fun a : V => (O.Ra a).comp (p1ncbIncl hFs0)) (a := v) (hRrm v hv) 0 (P₀ 0 x)
        exact h.trans (congrArg (O.Ra v 0) (congrArg Subtype.val (hP₀ _ hm2)))
      exact hUp _ (Rr v 0 (P₀ 0 x)) (hR ▸ O.rRa v hv _ _ hx)
    rEx := fun v hv ζ x hζ hx => hEx _ _ hζ (O.rTi v hv _ _ hx) }, rfl⟩

end ToG

/-! ## 4. The configuration of `M_p⁻¹ M_c` -/

lemma p1bvg_mobInv_inj (p : p1Conf3) : Injective (p1MobInv p) :=
  LeftInverse.injective (g := p1Mob p) (p1Mob_p1MobInv p)

/-- The configuration `q` with `M_q = M_p⁻¹ M_c`. -/
def p1bvgConf (c p : p1Conf3) : p1Conf3 :=
  ⟨(p1MobInv p c.1.1, p1MobInv p c.1.2.1, p1MobInv p c.1.2.2),
    (p1bvg_mobInv_inj p).ne c.2.1, (p1bvg_mobInv_inj p).ne c.2.2.1,
    (p1bvg_mobInv_inj p).ne c.2.2.2⟩

/-- **`M_q = M_p⁻¹ M_c`.** -/
theorem p1bvgConf_mob (c p : p1Conf3) (y : S2) :
    p1Mob (p1bvgConf c p) y = p1MobInv p (p1Mob c y) := by
  have h := p1Mob_unique (p1bvgConf c p) (p1bu1Aut c p) fun i => by
    change p1MobInv p (p1Mob c (pt i)) = _
    rw [p1Mob_eval]
    fin_cases i <;> rfl
  exact (congrFun h y).symm

end GWMemoir
