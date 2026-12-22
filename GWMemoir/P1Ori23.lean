import GWMemoir.P1Ori22
import GWMemoir.P1Ori20

/-!
# Complex linearity of the fibre maps `μ(σ, ·)` of the model bundle

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), and Proposition 3.39 (p. 98: the transitions of the bundle); read through the 2021
book, §8.3 (`μ : 𝐗 ₛ×_P W → W`) and Lemma 12.5.1 (`Tσ` and `μ(σ, ·)` acting on `Lin(f, x)`).

The invariance of the complex orientations under a morphism `σ : x → x'`
(`GWMemoir.p1ohOr_orMor`) asks that the fibre map `μ(σ, ·) : W_x → W_{x'}`, read in the chosen
charts (`morKx`), is complex linear.  Here this is deduced from the complex linearity of the
transitions `T` for given complex structures `J_i(x)` on the fibres `L_i(x)`, `P1Bu1CxFor J T`:

* `p1ohFK p`: the fibre `P⁻¹(x)` as the space `K_z = ρ(z)F` of a chart point `p` at `x`;
  `p1ohFK_transfer`, `p1ohFK_pullPt`: the change of the chart point, and the chart point carried
  along a local bundle isomorphism; **`p1ohFK_morKx`**: `morKx σ` is `μ(σ, ·)`;
* **`p1oh_transAct`**: for the bundle of a cocycle `T`, `μ` in the charts `K_i → K_j` is `T_{ij}`;
* `p1ohJW`, **`p1ohJK`**: the complex structures `J_i(x)` on the fibres of the model bundle and
  on the spaces `K` of the chosen chart points; `p1ohJK_sq`;
* `P1ohMorK`, **`p1ohJK_mor`**: `P1Bu1CxFor J T` gives `J_K² = -1` and
  `morKx σ (J_K v) = J_K (morKx σ v)` for every morphism `σ` of the model.  With `J = p1ohJA`
  (`ξ ↦ ξ ∘ j` on every chart, `GWMemoir.P1Ori22`) these are the fields `JK`, `JK_sq` and `morK`
  of `P1ohCxStr` for the model; `p1ordT.p1ohJK_mor` is the form with explicit transitions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. The fibre at a chart point -/

section Fibre

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x : X}
  (p : ChartPoint B x)

theorem p1oh_mem_source (v : P ⁻¹' {x}) : (v : Y) ∈ p.c.toPartialEquiv.source := by
  rw [p.c.source_eq]
  have hv : P v = x := v.2
  change P v ∈ p.c.φ.source
  rw [hv]
  exact p.mem_source

theorem p1oh_chart_eq (v : P ⁻¹' {x}) :
    p.c.toPartialEquiv v = (p.c.φ.model.E.toBase 1 p.z, (p.c.toPartialEquiv v).2) := by
  refine Prod.ext ?_ rfl
  rw [p.c.covers _ (p1oh_mem_source p v), show P v = x from v.2]
  exact p.toBase_z.symm

theorem p1oh_symm_mem {k : p.c.F 0} (hk : k ∈ p.K) :
    P (p.c.toPartialEquiv.symm (p.c.φ.model.E.toBase 1 p.z, k)) = x := by
  have hK : (p.c.φ.model.E.toBase 1 p.z, k) ∈ p.c.toPartialEquiv.target := by
    rw [p.c.target_eq]; exact p.mem_K_of_mem hk
  have hs := p.c.toPartialEquiv.map_target hK
  have h1 := p.c.covers _ hs
  rw [p.c.toPartialEquiv.right_inv hK] at h1
  rw [p.c.source_eq] at hs
  exact p.c.φ.toPartialEquiv.injOn hs p.mem_source (h1.symm.trans p.toBase_z)

/-- **The fibre `P⁻¹(x)` read in the chart point `p`**: `v ↦ Φ(v) ∈ {z} × K_z`. -/
def p1ohFK : P ⁻¹' {x} ≃L[ℝ] ↥p.K where
  toFun v := ⟨(p.c.toPartialEquiv v).2, (p.c.toPartialEquiv v).2,
    ρ_eq_self_of_mem_K p.c.isRetraction p.mem_U (by
      rw [← p1oh_chart_eq p v]
      have := p.c.toPartialEquiv.map_source (p1oh_mem_source p v)
      rwa [p.c.target_eq] at this)⟩
  map_add' v w := Subtype.ext ((p.c.fiber_linear x p.mem_source).map_add v w)
  map_smul' t v := Subtype.ext ((p.c.fiber_linear x p.mem_source).map_smul t v)
  invFun k := ⟨p.c.toPartialEquiv.symm (p.c.φ.model.E.toBase 1 p.z, k.1), p1oh_symm_mem p k.2⟩
  left_inv v := Subtype.ext (by
    change p.c.toPartialEquiv.symm (_, (p.c.toPartialEquiv v).2) = v
    rw [← p1oh_chart_eq p v]
    exact p.c.toPartialEquiv.left_inv (p1oh_mem_source p v))
  right_inv k := Subtype.ext (by
    change (p.c.toPartialEquiv (p.c.toPartialEquiv.symm _)).2 = k.1
    rw [p.c.toPartialEquiv.right_inv (by rw [p.c.target_eq]; exact p.mem_K_of_mem k.2)])
  continuous_toFun := (continuous_snd.comp (p.c.continuousOn_toFun.comp_continuous
    continuous_subtype_val (p1oh_mem_source p))).subtype_mk _
  continuous_invFun := (p.c.continuousOn_invFun.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun k => by
      rw [p.c.target_eq]; exact p.mem_K_of_mem k.2).subtype_mk _

theorem p1ohFK_coe (v : P ⁻¹' {x}) : (p1ohFK p v : p.c.F 0) = (p.c.toPartialEquiv v).2 := rfl

/-- **The change of the chart point.** -/
theorem p1ohFK_transfer (p' : ChartPoint B x) (v : P ⁻¹' {x}) :
    p.transferK p' (p1ohFK p v) = p1ohFK p' v := by
  refine Subtype.ext ?_
  rw [ChartPoint.coe_transferK_apply, p.fiberMap_apply_of_mem p' (p1ohFK p v).2, p1ohFK_coe,
    ← p1oh_chart_eq p v, p1ohFK_coe]
  change (p'.c.toPartialEquiv (p.c.toPartialEquiv.symm (p.c.toPartialEquiv v))).2 = _
  rw [p.c.toPartialEquiv.left_inv (p1oh_mem_source p v)]

/-- **The chart point carried along a local bundle isomorphism `L`** reads `v'` as the original
one reads `Φ_L(v')`. -/
theorem p1ohFK_pullPt {U U' : Set X} (L : StrongBundle.LocalIso B B U U') {x' : X}
    (h1 : p.c.φ.source ⊆ U') (hx' : x' ∈ U) (hϕ : L.ϕ x' = x) (v' : P ⁻¹' {x'}) (v : P ⁻¹' {x})
    (h : L.Φ v' = v) :
    (p1ohFK (L.pullPt p h1 hx' hϕ) v').1 = (p1ohFK p v).1 := by
  change (p.c.toPartialEquiv (L.Φ v')).2 = (p.c.toPartialEquiv v).2
  rw [h]

end Fibre

/-- The operator `e J e⁻¹`. -/
def p1ohCj {A A' : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [AddCommGroup A']
    [Module ℝ A'] [TopologicalSpace A'] (e : A ≃L[ℝ] A') (J : A →L[ℝ] A) : A' →L[ℝ] A' :=
  (e : A →L[ℝ] A').comp (J.comp (e.symm : A' →L[ℝ] A))

theorem p1ohCj_apply {A A' : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [AddCommGroup A'] [Module ℝ A'] [TopologicalSpace A'] (e : A ≃L[ℝ] A') (J : A →L[ℝ] A) (v : A) :
    p1ohCj e J (e v) = e (J v) := congrArg (fun z => e (J z)) (e.symm_apply_apply v)

section Mor

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B)

/-- **`morKx σ` is the fibre map `μ(σ, ·)`** read in the chosen chart points. -/
theorem p1ohFK_morKx (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x')
    (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (v : P ⁻¹' {x}) (v' : P ⁻¹' {x'})
    (h : E.μ ⟨(σ, v), (show P v = x from v.2).trans hx.symm⟩ = v') :
    E.morKx σ hx hx' hs hs' (p1ohFK (orPt B x hs) v) = p1ohFK (orPt B x' hs') v' := by
  have hΦ : (E.morIso σ).Φ v' = v := by
    rw [E.morIso_Φ_eq σ ((show P v' = x' from v'.2).trans hx'.symm)]
    have h0 : P v = X.src σ := (show P v = x from v.2).trans hx.symm
    have h2 : P (E.μ ⟨(σ, v), h0⟩) = X.src (X.inv σ) := (E.P_μ _).trans (X.src_inv σ).symm
    exact (E.μ_congr (show ((X.inv σ, (v' : W)) : Mor × W) = (X.inv σ, E.μ ⟨(σ, v), h0⟩) from
      Prod.ext rfl h.symm)).trans (E.μ_inv_μ ⟨(σ, v), h0⟩ h2)
  unfold EpStrongBundle.morKx
  rw [StrongBundle.LocalIso.morK_apply, p1ohFK_transfer]
  refine (congrArg _ (Subtype.ext ?_)).trans (p1ohFK_transfer _ (orPt B x' hs') v')
  exact (p1ohFK_pullPt _ (E.morIso σ) (restrPt_sub _ _ _ _) (EpStrongBundle.mem_tgtSet hx')
    (E.morIso_ϕ_eq hx hx') v' v hΦ).symm

variable (B) in
/-- Operators `J_x` on the fibres `P⁻¹(x)`, read on the spaces `K = Y_x` of the chosen chart
points. -/
def p1ohJKg (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})) (x : Obj) (hs : x ∈ X.PObj.smoothSet) :
    ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K := p1ohCj (p1ohFK (orPt B x hs)) (J x)

theorem p1ohJKg_sq (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})) (h : ∀ x v, J x (J x v) = -v)
    (x : Obj) (hs : x ∈ X.PObj.smoothSet) (k : ↥(orPt B x hs).K) :
    p1ohJKg B J x hs (p1ohJKg B J x hs k) = -k := by
  obtain ⟨v, rfl⟩ := (p1ohFK (orPt B x hs)).surjective k
  unfold p1ohJKg
  rw [p1ohCj_apply, p1ohCj_apply, h, map_neg]

/-- **`morKx σ` commutes with `J_K` when `μ(σ, ·)` commutes with `J`.** -/
theorem p1ohJKg_mor (J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})) (σ : Mor) {x x' : Obj}
    (hx : X.src σ = x) (hx' : X.tgt σ = x')
    (hJ : ∀ (v : P ⁻¹' {x}) (v' : P ⁻¹' {x'}),
      E.μ ⟨(σ, v), (show P v = x from v.2).trans hx.symm⟩ = v' →
      E.μ ⟨(σ, J x v), (show P (J x v) = x from (J x v).2).trans hx.symm⟩ = J x' v')
    (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (k : ↥(orPt B x hs).K) :
    E.morKx σ hx hx' hs hs' (p1ohJKg B J x hs k) =
      p1ohJKg B J x' hs' (E.morKx σ hx hx' hs hs' k) := by
  obtain ⟨v, rfl⟩ := (p1ohFK (orPt B x hs)).surjective k
  have hv : P v = X.src σ := (show P v = x from v.2).trans hx.symm
  let v' : P ⁻¹' {x'} := ⟨E.μ ⟨(σ, v), hv⟩, (E.P_μ _).trans hx'⟩
  unfold p1ohJKg
  rw [p1ohCj_apply, p1ohFK_morKx E σ hx hx' hs hs' v v' rfl, p1ohCj_apply]
  exact p1ohFK_morKx E σ hx hx' hs hs' _ _ (hJ v v' rfl)

end Mor

/-! ## 2. The bundle of a cocycle -/

section Coc

open Polyfold.GroupoidalCategory GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Polyfold.GCT.VectorBundle.StrongBundleUniformizerData

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (hG : ∀ i, Subsingleton (Ψ i).G) (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)
  (hB : MBTrans T S hmemS)

set_option quotPrecheck false in
local notation "QQ" => ofProposition_3_39 (mbFb hcov T hG S hmemS hB)
  (mb_proposition_3_39 hcov T hG S hmemS hB)
set_option quotPrecheck false in
local notation "MM" => (QQ).modelSEP (mbCover hcov T hG S hmemS hB).Ψ

variable (D) in
/-- The fibre of `⊔ K_i → ⊔ O_i` over `(i, q)` is `L_i(q)`. -/
def p1ohFLs (x : Σ i : ULift.{1} ι, (Ψ i.down).O) :
    (sigmaBundleProj (fun i : ULift.{1} ι => (D i.down).p) ⁻¹' {x}) ≃L[ℝ] (D x.1.down).rep.L x.2 :=
  (sigmaFiberCLE (fun i : ULift.{1} ι => (D i.down).p) x).trans ((D x.1.down).fiber x.2)

/-- The fibre of the model over `x = (i, q)` is `L_i(q)`. -/
def p1ohFL (x : (MM).Obj) : ((MM).P ⁻¹' {x}) ≃L[ℝ] (D x.1.down).rep.L x.2 := p1ohFLs D x

/-- **`μ(σ, ·)` is the transition `T_{ij}`**: if `μ(σ, v) = v'` for `σ : (i, q) → (j, q')`, then
`Ψ_i(q) ≅ Ψ_j(q')` and `T_{ij}(q, q')` carries the vector of `v` to that of `v'`. -/
theorem p1oh_transAct (σ : (MM).Mor) {x x' : (MM).Obj} (hx : (MM).X.src σ = x)
    (hx' : (MM).X.tgt σ = x') (v : (MM).P ⁻¹' {x}) (v' : (MM).P ⁻¹' {x'})
    (h : (MM).E.μ ⟨(σ, v), (show (MM).P v = x from v.2).trans hx.symm⟩ = v') :
    ∃ _ : MBRel Ψ x.1.down x.2 x'.1.down x'.2,
      T.T x.1.down x'.1.down x.2 x'.2 (p1ohFL hcov T hG S hmemS hB x v) =
        p1ohFL hcov T hG S hmemS hB x' v' := by
  subst hx hx'
  obtain ⟨⟨i, j⟩, a⟩ := σ
  obtain ⟨⟨i', k⟩, hv⟩ := v
  obtain ⟨w', hw'⟩ := v'
  change (⟨i', (D i'.down).p k⟩ : Σ i : ULift.{1} ι, (Ψ i.down).O) = ⟨i, a.src⟩ at hv
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  have hk' : (D i'.down).p k = a.src := eq_of_heq hk
  change (⟨j, transAct a k hk'⟩ : Σ i : ULift.{1} ι, (D i.down).K) = w' at h
  subst h
  have ho := obj_transAct a k hk'
  have hπ : (mbMu hcov T).groupoid.π (mbObj hcov T i'.down k) =
      (mbMu hcov T).groupoid.π (mbObj hcov T j.down (transAct a k hk')) :=
    (GroupoidStr.π_eq_π_iff _).2 ⟨(⟨(a.mor, mbObj hcov T i'.down k),
      (congrArg _ hk').trans a.src_mor.symm⟩ : (mbMu hcov T).EMor), rfl, ho.symm⟩
  obtain ⟨hr, hT⟩ := (mb_π_eq_iff hcov T k (transAct a k hk')).1 hπ
  have ht := p_transAct a k hk'
  have key : ∀ (q : (Ψ i'.down).O) (q' : (Ψ j.down).O) (h1 : (D i'.down).p k = q)
      (h2 : (D j.down).p (transAct a k hk') = q'), ∃ _ : MBRel Ψ i'.down q j.down q',
        T.T i'.down j.down q q' ((D i'.down).fiber q ⟨k, h1⟩) =
          (D j.down).fiber q' ⟨transAct a k hk', h2⟩ := by
    rintro _ _ rfl rfl
    exact ⟨hr, hT⟩
  exact key a.src a.tgt hk' ht

variable (J : ∀ i (x : (Ψ i).O), (D i).rep.L x →L[ℝ] (D i).rep.L x)

/-- **The operators `J_i(q)` on the fibres of the model.** -/
def p1ohJW (x : (MM).Obj) : ((MM).P ⁻¹' {x}) →L[ℝ] ((MM).P ⁻¹' {x}) :=
  p1ohCj (p1ohFL hcov T hG S hmemS hB x).symm (J x.1.down x.2)

theorem p1ohFL_JW (x : (MM).Obj) (v : (MM).P ⁻¹' {x}) :
    p1ohFL hcov T hG S hmemS hB x (p1ohJW hcov T hG S hmemS hB J x v) =
      J x.1.down x.2 (p1ohFL hcov T hG S hmemS hB x v) :=
  (p1ohFL hcov T hG S hmemS hB x).apply_symm_apply _

/-- `μ(σ, J v) = J μ(σ, v)` when the transitions `T` commute with `J`. -/
theorem p1ohJW_mor (hJ : ∀ i j x y, MBRel Ψ i x j y → ∀ v, T.T i j x y (J i x v) =
      J j y (T.T i j x y v))
    (σ : (MM).Mor) {x x' : (MM).Obj} (hx : (MM).X.src σ = x)
    (hx' : (MM).X.tgt σ = x') (v : (MM).P ⁻¹' {x}) (v' : (MM).P ⁻¹' {x'})
    (h : (MM).E.μ ⟨(σ, v), (show (MM).P v = x from v.2).trans hx.symm⟩ = v') :
    (MM).E.μ ⟨(σ, p1ohJW hcov T hG S hmemS hB J x v),
        (show (MM).P (p1ohJW hcov T hG S hmemS hB J x v) = x from
          (p1ohJW hcov T hG S hmemS hB J x v).2).trans hx.symm⟩ =
      p1ohJW hcov T hG S hmemS hB J x' v' := by
  set u := p1ohJW hcov T hG S hmemS hB J x v with hu
  have hu' : (MM).P u = (MM).X.src σ := (show (MM).P u = x from u.2).trans hx.symm
  let w' : (MM).P ⁻¹' {x'} := ⟨(MM).E.μ ⟨(σ, u), hu'⟩, ((MM).E.P_μ _).trans hx'⟩
  obtain ⟨hr, h1⟩ := p1oh_transAct hcov T hG S hmemS hB σ hx hx' v v' h
  obtain ⟨-, h2⟩ := p1oh_transAct hcov T hG S hmemS hB σ hx hx' u w' rfl
  have : w' = p1ohJW hcov T hG S hmemS hB J x' v' := by
    refine (p1ohFL hcov T hG S hmemS hB x').injective ?_
    rw [← h2, hu, p1ohFL_JW, p1ohFL_JW, hJ _ _ _ _ hr, h1]
  exact congrArg Subtype.val this

theorem p1ohJW_sq (h : ∀ i x v, J i x (J i x v) = -v) (x : (MM).Obj) (v : (MM).P ⁻¹' {x}) :
    p1ohJW hcov T hG S hmemS hB J x (p1ohJW hcov T hG S hmemS hB J x v) = -v := by
  refine (p1ohFL hcov T hG S hmemS hB x).injective ?_
  rw [p1ohFL_JW, p1ohFL_JW]
  exact (h _ _ _).trans (map_neg (p1ohFL hcov T hG S hmemS hB x) v).symm

end Coc

/-! ## 3. The model of the family -/

section Fam

open Polyfold.GroupoidalCategory
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N))
  (J : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)

/-- The model bundle `W_Ψ̄ → X_Ψ` of the family. -/
abbrev p1ohMX : SEP.{1} := (ofProposition_3_39 (p1gbFb D In h322 hT)
  (p1gb_proposition_3_39 D In h322 hT)).modelSEP (p1gbCover D In h322 hT).Ψ

local notation "MX" => p1ohMX D In h322 N hT

/-- **The complex structures `J_i(q)` on the fibres `Y_x`, `x = (i, q)`, of the model**, read in
the chosen chart points. -/
def p1ohJK (x : (MX).Obj) (hs : x ∈ (MX).X.PObj.smoothSet) :
    ↥(orPt (MX).B x hs).K →L[ℝ] ↥(orPt (MX).B x hs).K :=
  p1ohJKg (MX).B (p1ohJW (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322) (p1g2SZ D In h322)
    (p1gb_memS D In h322) hT.choose_spec.1 J) x hs

/-- **`J_K² = -1`, and the fibre maps of all morphisms of the model are complex linear**:
`J_K(x)² = -1` and `morKx σ ∘ J_K(x) = J_K(x') ∘ morKx σ` for `σ : x → x'`. -/
def P1ohMorK : Prop :=
  (∀ (x : (MX).Obj) (hs : x ∈ (MX).X.PObj.smoothSet) k,
    p1ohJK D In h322 N hT J x hs (p1ohJK D In h322 N hT J x hs k) = -k) ∧
  ∀ (σ : (MX).Mor) {x x' : (MX).Obj} (hx : (MX).X.src σ = x) (hx' : (MX).X.tgt σ = x')
    (hs : x ∈ (MX).X.PObj.smoothSet) (hs' : x' ∈ (MX).X.PObj.smoothSet) k,
    (MX).E.morKx σ hx hx' hs hs' (p1ohJK D In h322 N hT J x hs k) =
      p1ohJK D In h322 N hT J x' hs' ((MX).E.morKx σ hx hx' hs hs' k)

/-- **Complex linear transitions give complex linear fibre maps**: `P1ohMorK` for complex
structures `J_i(x)` for which the transitions `T` are complex linear. -/
theorem p1ohJK_mor (hJ : P1Bu1CxFor J hT.choose) : P1ohMorK D In h322 N hT J :=
  ⟨fun x hs k => p1ohJKg_sq _ (p1ohJW_sq _ _ _ _ _ _ J hJ.1) x hs k,
    fun σ _ _ hx hx' hs hs' k => p1ohJKg_mor (MX).E _ σ hx hx'
      (fun v v' h => p1ohJW_mor _ _ _ _ _ _ J hJ.2 σ hx hx' v v' h) hs hs' k⟩

end Fam

p1ord_translate GWMemoir.p1ohJK_mor

end GWMemoir
