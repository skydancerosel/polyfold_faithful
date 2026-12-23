import GWMemoir.P1WId18
import GWMemoir.P1BunV10

/-!
# The fibres at the glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8) and
Section 4.

* `p1wi_fun_iso`, **`p1wi_base_iso`**: the class of the map of a stable map along an isomorphism of
  the domain with `S²` and other marked points;
* **`p1wi_at_mod`**: the relation `P1bvgMod` between the forms along sections near the identity and
  the forms along a stable map `α` is a linear bijection onto the forms of class `2` along `α`;
* **`p1wi_at_glued`**: a fibre with maps to and from these forms near a point;
* **`p1wi_at_Ne`**, **`p1wi_at_Te`**, **`p1wi_at_C11`**: the fibres of the nodal charts over the
  points with all gluing parameters `≠ 0` are the forms of class `(2, δ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Maps along isomorphisms -/

section Fun

variable {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n}

/-- **The class `H³_loc` of a continuous map to `S²`** in charts. -/
theorem p1wi_hloc_of_isHlocNear {u : X.S → S2} (hu : Continuous u) {x : X.S}
    (h : X.IsHlocNear (E := E2) 3 u x) : SobInvHloc 3 (fun y => (u y : E3)) x := by
  obtain ⟨ε, hε, -, hH⟩ := h
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set φ := extChartAt 𝓘(ℝ, E2) (u x)
  have hsy : ψ.symm (ψ x) = x := ψ.left_inv (mem_extChartAt_source x)
  have hcs : ContinuousAt ψ.symm (ψ x) := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) x
  have hsrc : ∀ᶠ v in 𝓝 (ψ x), u (ψ.symm v) ∈ φ.source := by
    refine (hu.continuousAt.comp hcs).preimage_mem_nhds ?_
    change φ.source ∈ 𝓝 (u (ψ.symm (ψ x)))
    rw [hsy]
    exact extChartAt_source_mem_nhds _
  have htg : ∀ᶠ v in 𝓝 (ψ x), v ∈ ψ.target :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have h1 : SobInvAt sobInv_LE2 3 (fun v => φ (u (ψ.symm v))) (ψ x) := by
    refine p1wi_of_memH' ((hsrc.and htg).mono fun v hv => ?_) hε fun ℓ => hH ℓ
    exact ContinuousAt.comp (g := φ) (f := fun v => u (ψ.symm v)) (continuousAt_extChartAt' hv.1)
      (hu.continuousAt.comp (continuousAt_extChartAt_symm'' hv.2))
  have h2 := p1wi_comp h1 (T := s2Inc (u x))
    (Eventually.of_forall fun _ => (contDiff_s2Inc _).contDiffAt)
  refine SobInvAt.congr h2 (hsrc.mono fun v hv => ?_)
  exact congrArg Subtype.val (φ.left_inv hv)

/-- **Functions of class `H^k_loc` along an isomorphism.** -/
theorem p1wi_fun_iso {X Y : NodalSurface m} (f : X.Iso Y) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {g : Y.S → E} {x : X.S} (h : SobInvHloc k g (f.φ x)) :
    SobInvHloc k (g ∘ f.φ) x := by
  have P := p1wi_par_chartG x
  have P' : P1WiPar (fun a => f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a))
      (fun y => extChartAt 𝓘(ℝ, E2) x (f.φ.symm y)) (extChartAt 𝓘(ℝ, E2) x x) := by
    have hc : Tendsto f.φ.symm (𝓝 (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x))))
        (𝓝 ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x))) := by
      have := f.φ.symm.continuous.tendsto
        (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x)))
      rwa [f.φ.symm_apply_apply] at this
    refine ⟨P.smooth.mono fun a ha => f.φ.contMDiff.contMDiffAt.comp a ha,
      (hc.eventually P.smooth_inv).mono fun y hy => hy.comp y f.φ.symm.contMDiff.contMDiffAt,
      P.left.mono fun a ha => ?_, (hc.eventually P.right).mono fun y hy => ?_⟩
    · exact (congrArg (extChartAt 𝓘(ℝ, E2) x) (f.φ.symm_apply_apply _)).trans ha
    · exact (congrArg f.φ hy).trans (f.φ.apply_symm_apply y)
  exact p1wi_fun_change (L := sobInv_LE2) (L' := sobInv_LE2) (p1wi_par_chartG (f.φ x)) P'
    (by rw [extChartAt_to_inv, extChartAt_to_inv]) (f := g) h

/-- **The map of a stable map along an isomorphism** of `S²`, with some marked points, and its
domain. -/
theorem p1wi_base_iso {d : ℝ} {α : StableMap omS2 n 3 d} {z : Fin n → S2}
    {hz : Injective z} {hzn : ∀ i, ∀ p ∈ sphere3.nodes, z i ∉ p}
    (f : (sphere3.setMarked z hz hzn).Iso α.dom) :
    P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) (α.u ∘ f.φ) := by
  refine ⟨α.continuous.comp f.φ.continuous, fun _ y _ => ?_, fun _ y hy => ?_⟩
  · have hy : ∀ q ∈ α.dom.nodes, f.φ y ∉ q := fun q hq h => by
      obtain ⟨q', hq', -⟩ := (p1wi_nodal_iso f y).1 ⟨q, hq, h⟩
      exact absurd hq' (notMem_empty q')
    exact p1wi_fun_iso f (p1wi_hloc_of_isHlocNear α.continuous (α.regular _ hy))
  · obtain ⟨q, hq, -⟩ := hy; exact absurd hq (notMem_empty q)

end Fun

/-! ## 2. The forms along sections near the identity -/

section Mod

variable {d : ℝ}

/-- A holomorphic diffeomorphism of `S²` as an isomorphism, with transported marked points. -/
def p1wiHolIso (χ : S2D) (hχ : P1BvgHol χ) :
    (sphere3.setMarked (fun i => χ (pt i)) (χ.injective.comp pt_injective)
      fun _ _ hp => absurd hp (notMem_empty _)).Iso sphere3 where
  φ := χ.symm
  holo y := hχ.symm y
  marked i := χ.symm_apply_apply (pt i)
  nodes := by simp [sphere3, NodalSurface.setMarked]

/-- **The forms along sections near the identity and the forms along a stable map** with domain
`S²`: the relation `P1bvgMod` is a linear bijection onto the forms of class `2`. -/
theorem p1wi_at_mod {χ : S2D} (hχ : P1BvgHol χ) (p : p1Conf3)
    {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
    (hmonos : StrictMono δs) (δ : ℝ) (α : StableMap omS2 3 3 d)
    (hu : ∀ φ φ' : α.dom.Iso sphere3, φ = φ') {w₀ : (s2FibSc jStd hA δs h0s hmonos) 0}
    {ζ₀ : Form E2 α.dom} (h₀ : P1bvgMod χ p hA δs h0s hmonos w₀ α ζ₀) :
    P1WiAt α.dom α.u δ fun (w : (s2FibSc jStd hA δs h0s hmonos) 0) ζ =>
      P1bvgMod χ p hA δs h0s hmonos w α ζ := by
  obtain ⟨φ, hh, Ki, hK, hK', -, -⟩ := h₀
  set ξ := p1bvgXi χ (p1bvgT p φ) with hξ
  set g := p1wiHolIso χ hχ
  set f := g.trans φ.symm
  set u : S2 → S2 := α.u ∘ f.φ with hudef
  have hC : P1WiComps (fun _ : Unit => (id : S2 → S2)) := p1wiComps_id
  have hJ : ∀ (w : Unit) (y : S2), sphere3.j.J y = jStdMap y := fun _ _ => rfl
  have hB : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) u := p1wi_base_iso f
  have hB₀ : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) ncMU :=
    p1wi_base_smooth contMDiff_ncMU.continuous fun _ => contMDiff_ncMU
  have hex : ∀ y : S2, ncM_localAddition.ex ⟨ncMU y, ξ y⟩ = (p1MobAut p).ψ (u y) := fun y =>
    p1bvgXi_ex hh y
  have hE := hB.map (p1MobAut p).smooth_ψ
  have h1 := p1wi_trs_M hB₀ hE ξ fun y => (hex y).symm
  have h3 := (p1wi_trs_d (p1MobAut p) hE).comp h1
  have hNu : (p1MobAut p).φ ∘ ((p1MobAut p).ψ ∘ u) = u := funext fun y => (p1MobAut p).right _
  have h4 : P1WiTrs (X := sphere3) (fun _ : Unit => (id : S2 → S2)) ncMU u (p1bvLS p ξ) := by
    replace h3 := hNu ▸ h3
    have e : p1bvLS p ξ = fun y => ((p1MobAut p).d (((p1MobAut p).ψ ∘ u) y)).comp
        (ncM_localAddition.transport jStd (ncMU y) (ξ y)) := funext fun y => by
      rw [p1bvLS, hex]; rfl
    rw [e]; exact h3
  have hLJ : ∀ y : S2, (p1bvLS p ξ y).comp (jStd.J (ncMU y)) =
      (jStd.J (u y)).comp (p1bvLS p ξ y) := fun y => by
    have h := p1bz10_tr_J (p1MobAut p) ncM_localAddition (ncMU y) (ξ y)
    have e : (p1MobAut p).φ (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) = u y := by
      rw [hex]; exact (p1MobAut p).right _
    rw [e] at h; exact h
  let rd : (s2FibSc jStd hA δs h0s hmonos) 0 →ₗ[ℝ] (fibreBlocks A δs h0s hmonos) 0 :=
    (fibreSpace jStd A δs h0s hmonos).subtype
  have hrd : ∀ v, v ∈ fibreSpace jStd A δs h0s hmonos ↔ ∃ l, rd l = v := fun v =>
    ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, fun ⟨l, hl⟩ => hl ▸ l.2⟩
  have h5 := p1wi_at_val (X := sphere3) (h0 := h0s) (hmono := hmonos) hC hJ hB₀ hB
    (p1wi_atl_sm hA) hK hK' hLJ h4 rd hrd
  have h6 := p1wi_at_set (X := sphere3) (fun i => χ (pt i)) (χ.injective.comp pt_injective)
    (fun _ _ hp => absurd hp (notMem_empty _)) (p1wi_at_smooth (X := sphere3) rfl δ h5)
  have hff : ∀ x, f.φ (f.symm.φ x) = x := fun x => f.φ.apply_symm_apply x
  have hff' : ∀ x, f.symm.φ (f.φ x) = x := fun x => f.φ.symm_apply_apply x
  have huf : u ∘ f.symm.φ = α.u := funext fun x => congrArg α.u (hff x)
  have hE1 : ∀ ζ : Form E2 α.dom, f.symm.pullbackForm (f.pullbackForm ζ) = ζ := fun ζ => by
    rw [← NodalSurface.Iso.pullbackForm_trans]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ hff ζ
  have hE2 : ∀ ζ : Form E2 (sphere3.setMarked (fun i => χ (pt i)) (χ.injective.comp pt_injective)
      fun _ _ hp => absurd hp (notMem_empty _)),
      f.pullbackForm (f.symm.pullbackForm ζ) = ζ := fun ζ => by
    rw [← NodalSurface.Iso.pullbackForm_trans]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ hff' ζ
  refine P1WiBij.map (V := Form E2 α.dom)
    (V' := Form E2 (sphere3.setMarked (fun i => χ (pt i)) (χ.injective.comp pt_injective)
      fun _ _ hp => absurd hp (notMem_empty _)))
    h6 (fun ζ => f.pullbackForm ζ) (fun ζ => f.symm.pullbackForm ζ) hE1 hE2
    (fun ζ ζ' => funext fun y => ContinuousLinearMap.add_comp _ _ _)
    (fun r ζ => funext fun y => ContinuousLinearMap.smul_comp _ _ _)
    (fun ζ h => h.pull f α.continuous) (fun ζ h => ?_) fun w ζ => ?_
  · have h7 := h.pull f.symm hB.cont
    exact huf ▸ h7
  · have hfg : f.pullbackForm ζ = zwPull χ.symm (φ.symm.pullbackForm ζ : Form E2 sphere3) :=
      NodalSurface.Iso.pullbackForm_trans g φ.symm ζ
    constructor
    · rintro ⟨φ', -, Ki', h7, h8, h9, h10⟩
      obtain rfl := hu φ' φ
      have e : Ki' = Ki := funext fun z => p1by_inv_unique (h8 z) (hK z)
      subst e
      refine ⟨fun y => ?_, ?_⟩
      · rw [hfg]
        exact NodalSurface.Iso.pullbackForm_mem jStd g (h9 (χ.symm y))
      · rw [hfg]; exact h10
    · rintro ⟨h7, h8⟩
      refine ⟨φ, hh, Ki, hK, hK', fun y => ?_, ?_⟩
      · have h9 := h7 (χ y)
        rw [hfg] at h9
        have h10 := NodalSurface.Iso.pullbackForm_mem jStd g.symm
          (ξ' := zwPull χ.symm (φ.symm.pullbackForm ζ : Form E2 sphere3)) (x := y) h9
        have e1 : g.symm.pullbackForm (zwPull χ.symm (φ.symm.pullbackForm ζ : Form E2 sphere3)) =
            φ.symm.pullbackForm ζ := by
          change g.symm.pullbackForm (g.pullbackForm (φ.symm.pullbackForm ζ)) = _
          rw [← NodalSurface.Iso.pullbackForm_trans]
          exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => χ.symm_apply_apply x) _
        rw [e1] at h10
        have e2 : u (χ y) = α.u (φ.symm.φ y) :=
          congrArg (fun z => α.u (φ.symm.φ z)) (χ.symm_apply_apply y)
        rw [← e2]; exact h10
      · rw [← hfg]; exact h8

/-- The isomorphisms of a surface with `sphere3` are unique. -/
theorem p1wi_iso_sphere {X : NodalSurface 3} (φ φ' : X.Iso sphere3) : φ = φ' := by
  have h1 : ∀ y, φ.φ y = φ'.φ y := fun y => by
    have h := p1sm_sphere3_iso_apply (φ'.symm.trans φ) (φ'.φ y)
    have h2 : φ.φ (φ'.φ.symm (φ'.φ y)) = φ'.φ y := h
    rwa [φ'.φ.symm_apply_apply] at h2
  obtain ⟨a, b, c, d⟩ := φ
  obtain ⟨a', b', c', d'⟩ := φ'
  obtain rfl : a = a' := Diffeomorph.ext h1
  rfl

end Mod

/-! ## 3. The glued points -/

section Glued

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop} {χ : S2D} {p : p1Conf3}
  {A : SectionAtlas (E := E2) sphere3 ncMU} {hA : DiscsInCharts A} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The fibre at a glued point** is the space of the forms of class `2` along the stable map. -/
theorem p1wi_at_glued (hχ : P1BvgHol χ) (δ : ℝ) {x : ULift.{1} O}
    (h1 : P1bvgOut Φ ob Rp χ p hA δs h0s hmonos x) (h2 : P1bvgIn Φ ob Rp χ p hA δs h0s hmonos x)
    (hex : ∀ v, ∃ ζ, Rp x v ζ) (huniq : ∀ v w ζ, Rp x v ζ → Rp x w ζ → v = w) :
    P1WiAt (ob x).dom (ob x).u δ (Rp x) := by
  obtain ⟨G₁, L₁, -, hx₁, -, H₁⟩ := h1
  obtain ⟨G₂, L₂, -, hx₂, -, H₂⟩ := h2
  obtain ⟨ζ₀, hζ₀⟩ := hex 0
  have h3 := p1wi_at_mod hχ p hA δs h0s hmonos δ (ob x) p1wi_iso_sphere (H₁ x hx₁ _ _ hζ₀)
  have h4 : ∀ w, Φ.P x.down.1.1 0 (L₂ x.down.1 w) = L₂ x.down.1 w := fun w => by
    obtain ⟨ζ, -, hζ⟩ := h3.exi w
    exact (H₂ x hx₂ w ζ hζ).1
  exact P1WiBij.fib (V := Form E2 (ob x).dom) h3 (fun v => L₁ x.down.1 v.1.down)
    (fun w => ⟨⟨L₂ x.down.1 w⟩, (p1f_mem_LU Φ).2 (h4 w)⟩)
    (fun v w => Subtype.ext (ULift.ext _ _ (map_add _ _ _)))
    (fun r v => Subtype.ext (ULift.ext _ _ (map_smul _ _ _)))
    (fun v ζ hv => H₁ x hx₁ v ζ hv) (fun w ζ hw => (H₂ x hx₂ w ζ hw).2 _ rfl) hex huniq

end Glued

/-! ## 4. The charts -/

section Charts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (TF : P1GBTFit D)
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **The fibres of `N_{s,j}` over `a ≠ 0`.** -/
theorem p1wi_at_Ne (H : P1bvgHemi D) {s : Fin 3} {j : Fin nN} (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha : x.down.1.1 ≠ 0) :
    P1WiAt (p1bz7Ob D (.N s j) x).dom (p1bz7Ob D (.N s j) x).u D.d
      (p1bz12N NF In h322 s j (hrN s j) x).Rep := by
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_N In h322 hrN H x ha
  have h := p1bvg_loc_N NF In h322 s j (hrN s j) hχ p hA' ha hn
  exact p1wi_at_glued hχ D.d h.1 h.2 (p1bz12N NF In h322 s j (hrN s j) x).ex
    (p1bz12N NF In h322 s j (hrN s j) x).uniq

/-- **The fibres of `T_j` over `a ≠ 0`.** -/
theorem p1wi_at_Te (H : P1bvgHemi D) {j : Fin nT} (x : (p1gbΨ D In h322 (.T j)).O)
    (ha : p1bvTa In h322 j x ≠ 0) :
    P1WiAt (p1bz7Ob D (.T j) x).dom (p1bz7Ob D (.T j) x).u D.d
      (p1bz13T TF In h322 j (hrT j) x).Rep := by
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_T (TF := TF) In h322 hrT H x ha
  have h := p1bvg_loc_T TF In h322 j (hrT j) hχ p hA' ha hn
  exact p1wi_at_glued hχ D.d h.1 h.2 (p1bz13T TF In h322 j (hrT j) x).ex
    (p1bz13T TF In h322 j (hrT j) x).uniq

/-- **The fibres of `C_{s,j}` over `a₁ ≠ 0 ≠ a₂`.** -/
theorem p1wi_at_C11 (H : P1bvgHemi D) {s : Fin 3} {j : Fin nC} (x : (p1gbΨ D In h322 (.C s j)).O)
    (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1WiAt (p1bz7Ob D (.C s j) x).dom (p1bz7Ob D (.C s j) x).u D.d
      ((p1byReal CF In h322 hrN hrT hrC).Rep (.C s j) x) := by
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_C CF In h322 hrC H x h1 h2
  have h := p1bvg_loc_C CF In h322 hrC s j hχ p hA' h1 h2
    (Rp := fun y v ζ => (p1byReal CF In h322 hrN hrT hrC).Rep (.C s j) y v ζ)
    (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) hn
  exact p1wi_at_glued hχ D.d h.1 h.2 (fun v => (p1byReal CF In h322 hrN hrT hrC).ex (.C s j) x v)
    fun v w ζ => (p1byReal CF In h322 hrN hrT hrC).uniq (.C s j) x v w ζ

end Charts

end GWMemoir
