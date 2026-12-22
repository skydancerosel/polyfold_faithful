import GWMemoir.P1Ori38

/-!
# Complex structures characterized by evaluations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `T_z` be functions on the base with values in a vector space `V`, and `j` a map `V → V → V`.
The complex structure `J_x` of the tangent space is determined by `dT_z(J_x v) = j(T_z(x), dT_z v)`
for all `z`, when the derivatives `dT_z` separate the vectors.  Such structures are preserved by
the morphisms which preserve the `T_z`.

* `P1olEv p g L`: `L` is the derivative of `g` at the chart point `p`; `P1olEv.unique`, `.comp`,
  `.transfer`, `.pull`, `p1olEv_mor`;
* `P1olAt j T J_K x₀`: complex linear operators over a ball of a chart with full fibres at `x₀`, whose
  complex structures are characterized by the `T_z`;
* `P1olIsJ`, `P1olAt.exists_J`, `p1ol_exists_cxStr`: the complex structures obtained from them;
* `p1ol_family_gen`: the orientation over the glued points for a general section;
* **`p1ol_glued_of_loc`**: the form with the value `p1OrMz p` at the points `(p, 0)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v u' v'

/-! ## 1. Derivatives of functions at chart points -/

section Ev

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **`L` is the derivative of `g : X → V` at `x` on `T_xX`**, read in the chart point `p`; only the
germ of `g` at `x` enters. -/
def P1olEv {x : X} (p : ChartPoint B x) (g : X → V) (L : ↥p.T → V) : Prop :=
  ∃ W : Set (p.c.φ.model.E 0), IsRelOpenInQuadrant p.c.φ.model.E p.c.φ.model.C W ∧ W ⊆ p.c.U ∧
    p.z ∈ p.c.φ.model.E.lvlSet W 1 ∧
    IsSc1 (F := ScBanach.const V) W (fun u => g (p.c.φ.symm (r p.c.R u))) ∧
    ∀ v : ↥p.T, L v = scDeriv (F := ScBanach.const V) W
      (fun u => g (p.c.φ.symm (r p.c.R u))) p.z v

/-- The preimage of an open set under a map which is continuous on a relatively open set is relatively
open. -/
theorem p1ol_relOpen_preimage {E : ScBanach} {C W : Set (E 0)} (hW : IsRelOpenInQuadrant E C W)
    {Z : Type*} [TopologicalSpace Z] {h : E 0 → Z} (hh : ContinuousOn h W) {N : Set Z}
    (hN : IsOpen N) : IsRelOpenInQuadrant E C (W ∩ h ⁻¹' N) := by
  obtain ⟨O, hO, e⟩ := continuousOn_iff'.1 hh N hN
  rw [inter_comm, e, inter_comm]
  exact hW.inter_isOpen hO

theorem p1ol_sc1_cont {E F : ScBanach} {W : Set (E 0)} {h : E 0 → F 0} (hh : IsSc1 W h) :
    ContinuousOn h W := by
  have h0 := hh.isSc1With_scDeriv.isSc0.continuousOn 0
  rw [E.lvlSet_zero] at h0
  exact h0.congr fun u _ => (levelMap_zero h u).symm

variable {x : X} {p q : ChartPoint B x} {g g' : X → V}

/-- The point `r(u)` of the chart, as a point of `X`, depends continuously on `u`. -/
theorem p1ol_pt_cont (p : ChartPoint B x) :
    ContinuousOn (fun u => p.c.φ.symm (r p.c.R u)) p.c.U := by
  have h1 : ContinuousOn (r p.c.R) p.c.U :=
    p1ol_sc1_cont (r_isScSmooth p.c.relOpen p.c.isRetraction).isSc1
  exact p.c.φ.continuousOn_invFun.comp h1 fun u hu => p.c.r_mem_O hu

theorem p1ol_pt_z (p : ChartPoint B x) :
    p.c.φ.symm (r p.c.R (p.c.φ.model.E.toBase 1 p.z)) = x := by
  rw [p.r_toBase_z, p.toBase_z, p.c.φ.symm_apply_apply p.mem_source]

theorem P1olEv.congr_of {L : ↥p.T → V} (h : P1olEv p g L) {N : Set X}
    (hN : IsOpen N) (hx : x ∈ N) (e : ∀ y ∈ N, g' y = g y) : P1olEv p g' L := by
  obtain ⟨W, hW, hWU, hz, hs, hL⟩ := h
  have hW' := p1ol_relOpen_preimage hW ((p1ol_pt_cont p).mono hWU) hN
  have hz' : p.z ∈ p.c.φ.model.E.lvlSet (W ∩ (fun u => p.c.φ.symm (r p.c.R u)) ⁻¹' N) 1 :=
    ⟨hz, by change p.c.φ.symm (r p.c.R (p.c.φ.model.E.toBase 1 p.z)) ∈ N; rwa [p1ol_pt_z]⟩
  have he : EqOn (fun u => g (p.c.φ.symm (r p.c.R u))) (fun u => g' (p.c.φ.symm (r p.c.R u)))
      (W ∩ (fun u => p.c.φ.symm (r p.c.R u)) ⁻¹' N) := fun u hu => (e _ hu.2).symm
  have hs' : IsSc1 (F := ScBanach.const V) (W ∩ (fun u => p.c.φ.symm (r p.c.R u)) ⁻¹' N)
      (fun u => g' (p.c.φ.symm (r p.c.R u))) :=
    (hs.of_subset inter_subset_left).congr he
  exact ⟨_, hW', inter_subset_left.trans hWU, hz', hs', fun v => (hL v).trans
    (congrArg (fun T : p.c.φ.model.E 0 →L[ℝ] V => T v.1)
      (scDeriv_eq_of_eqOn_relOpen hW' hs hs' inter_subset_left subset_rfl he hz'))⟩

theorem P1olEv.unique {L L' : ↥p.T → V} (h : P1olEv p g L) (h' : P1olEv p g L') : L = L' := by
  obtain ⟨W, hW, hWU, hz, hs, hL⟩ := h
  obtain ⟨W', hW', hWU', hz', hs', hL'⟩ := h'
  have hW₂ : IsRelOpenInQuadrant p.c.φ.model.E p.c.φ.model.C (W ∩ W') := by
    obtain ⟨O, hO, rfl⟩ := hW.relOpen
    obtain ⟨O', hO', rfl⟩ := hW'.relOpen
    exact ⟨hW.isPartialQuadrant, O ∩ O', hO.inter hO', (inter_inter_distrib_right _ _ _).symm⟩
  exact funext fun v => (hL v).trans ((congrArg (fun T : p.c.φ.model.E 0 →L[ℝ] V => T v.1)
    (scDeriv_eq_of_eqOn_relOpen hW₂ hs hs' inter_subset_left inter_subset_right (fun _ _ => rfl)
      ⟨hz, hz'⟩)).trans (hL' v).symm)

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}

/-- **The chain rule**: `d(g ∘ τ) = dg ∘ dτ`, for a map `τ` between the domains of two chart
points. -/
theorem P1olEv.comp {x' : X'} {q : ChartPoint B' x'} {g' : X' → V} {L : ↥p.T → V}
    (h : P1olEv p g L) {W₀ : Set (q.c.φ.model.E 0)}
    (hW₀ : IsRelOpenInQuadrant q.c.φ.model.E q.c.φ.model.C W₀) (hU₀ : W₀ ⊆ q.c.U)
    (hz₀ : q.z ∈ q.c.φ.model.E.lvlSet W₀ 1) {τ : q.c.φ.model.E 0 → p.c.φ.model.E 0}
    (hτ : IsSc1 W₀ τ) (hτU : MapsTo τ W₀ p.c.U) (hτz : levelMap τ 1 q.z = p.z)
    (hτz' : τ (q.c.φ.model.E.toBase 1 q.z) = p.c.φ.model.E.toBase 1 p.z)
    (e : ∀ u ∈ W₀, g' (q.c.φ.symm (r q.c.R u)) = g (p.c.φ.symm (r p.c.R (τ u))))
    (L' : ↥q.T → V) (hL' : ∀ w, ∃ v : ↥p.T, v.1 = scDeriv W₀ τ q.z w.1 ∧ L' w = L v) :
    P1olEv q g' L' := by
  obtain ⟨W, hW, hWU, hz, hs, hL⟩ := h
  obtain ⟨O, hO, hWO⟩ := hW.relOpen
  obtain ⟨O', hO', hUO⟩ := p.c.relOpen.relOpen
  have hW' := p1ol_relOpen_preimage hW₀ (p1ol_sc1_cont hτ) hO
  have hC : ∀ u ∈ p.c.U, u ∈ O → u ∈ W := fun u hu h => by
    rw [hWO]; rw [hUO] at hu; exact ⟨h, hu.2⟩
  have hm : MapsTo τ (W₀ ∩ τ ⁻¹' O) W := fun u hu => hC _ (hτU hu.1) hu.2
  have hz' : q.z ∈ q.c.φ.model.E.lvlSet (W₀ ∩ τ ⁻¹' O) 1 := ⟨hz₀, by
    change τ (q.c.φ.model.E.toBase 1 q.z) ∈ O
    rw [hτz']
    have : p.c.φ.model.E.toBase 1 p.z ∈ W := hz
    rw [hWO] at this
    exact this.1⟩
  have hτ' := hτ.of_subset (inter_subset_left (s := W₀) (t := τ ⁻¹' O))
  have hcomp := (theorem_1_3_1' hW'.isScDomain hW.isScDomain hτ' hs hm).1
  have he : EqOn ((fun u => g (p.c.φ.symm (r p.c.R u))) ∘ τ)
      (fun u => g' (q.c.φ.symm (r q.c.R u))) (W₀ ∩ τ ⁻¹' O) := fun u hu => (e u hu.1).symm
  have hs' : IsSc1 (F := ScBanach.const V) (W₀ ∩ τ ⁻¹' O)
      (fun u => g' (q.c.φ.symm (r q.c.R u))) := hcomp.congr he
  refine ⟨_, hW', inter_subset_left.trans hU₀, hz', hs', fun w => ?_⟩
  obtain ⟨v, hv, hLv⟩ := hL' w
  have h1 := scDeriv_comp_apply' hW' hW hτ' hs hm hz' w.1
  rw [hτz] at h1
  have h2 : scDeriv (W₀ ∩ τ ⁻¹' O) τ q.z = scDeriv W₀ τ q.z :=
    scDeriv_eq_of_eqOn_relOpen hW' hτ' hτ subset_rfl inter_subset_left (fun _ _ => rfl) hz'
  have h3 := scDeriv_eq_of_eqOn_relOpen hW' hcomp hs' subset_rfl subset_rfl he hz'
  rw [h2, ← hv] at h1
  rw [hLv, hL v, h1]
  exact congrArg (fun T : q.c.φ.model.E 0 →L[ℝ] V => T w.1) h3

theorem p1ol_source_U (c : StrongBundleChart PX P) {y : X} (hy : y ∈ c.φ.source) :
    c.φ y ∈ c.U ∧ r c.R (c.φ y) = c.φ y := by
  have h : c.φ y ∈ (c.isRetraction.baseRetraction c.relOpen).retract := by
    rw [c.base_retract]; exact c.φ.mapsTo_model _ hy
  exact ⟨(c.isRetraction.baseRetraction c.relOpen).retract_subset h,
    (c.isRetraction.baseRetraction c.relOpen).apply_eq_self_of_mem_retract h⟩

/-- **Another chart point at the same point.** -/
theorem P1olEv.transfer {L : ↥p.T → V} (h : P1olEv p g L) (q : ChartPoint B x) :
    P1olEv q g fun w => L (q.transferT p w) := by
  refine h.comp (q := q) (q.baseRet p).relOpen (q.baseRet_U_subset p) (q.z_mem_baseRet p)
    (q.isSc1_transition p) (fun u hu => ?_) (q.levelMap_transition p) ?_ (fun u hu => ?_) _
    fun w => ⟨q.transferT p w, rfl, rfl⟩
  · obtain ⟨y, hy, hy', hyu⟩ := q.exists_eq_of_mem_baseRet p hu
    change q.c.φ.transition p.c.φ (r q.c.R u) ∈ _
    rw [hyu, q.c.φ.transition_apply p.c.φ hy]
    exact (p1ol_source_U p.c hy').1
  · change q.c.φ.transition p.c.φ (r q.c.R _) = _
    rw [q.r_toBase_z, q.transition_toBase_z p]
  · obtain ⟨y, hy, hy', hyu⟩ := q.exists_eq_of_mem_baseRet p hu
    change g (q.c.φ.symm (r q.c.R u)) = g (p.c.φ.symm (r p.c.R (q.c.φ.transition p.c.φ
      (r q.c.R u))))
    rw [hyu, q.c.φ.transition_apply p.c.φ hy, q.c.φ.symm_apply_apply hy,
      (p1ol_source_U p.c hy').2, p.c.φ.symm_apply_apply hy']

/-- **A carried chart point**: `d(g ∘ ϕ)` at `a`, read in the chart point carried from `p`, is
`dg` at `ϕ(a)`, read in `p`. -/
theorem P1olEv.pull {U : Set X'} {U' : Set X} (Λ : StrongBundle.LocalIso B' B U U') {a : X'}
    {L : ↥p.T → V} (h : P1olEv p g L) (hsub : p.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : Λ.ϕ a = x) :
    P1olEv (Λ.mpullPt p hsub ha hϕ) (g ∘ Λ.ϕ) L := by
  obtain ⟨W, hW, hWU, hz, hs, hL⟩ := h
  have he : EqOn (fun u => g (p.c.φ.symm (r p.c.R u)))
      (fun u => (g ∘ Λ.ϕ) ((Λ.mpullPt p hsub ha hϕ).c.φ.symm (r p.c.R u))) W := fun u hu => by
    change g (p.c.φ.symm (r p.c.R u)) = g (Λ.ϕ (Λ.g (p.c.φ.symm (r p.c.R u))))
    rw [Λ.base.right_inv _ (hsub (p.c.φ.symm_mapsTo (p.c.r_mem_O (hWU hu))))]
  have hs' := hs.congr he
  exact ⟨W, hW, hWU, hz, hs', fun v => (hL v).trans
    (congrArg (fun T : p.c.φ.model.E 0 →L[ℝ] V => T v.1)
      (scDeriv_eq_of_eqOn_relOpen hW hs hs' subset_rfl subset_rfl he hz))⟩

end Ev

/-! ## 2. Morphisms -/

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Derivatives of invariant functions**: if `g` takes the same values at the two ends of the
morphisms between points of the open set `R`, then `dg(x') ∘ Tσ = dg(x)` for `σ : x → x'`, `x`,
`x' ∈ R`. -/
theorem p1olEv_mor {g : Obj → V} {R : Set Obj} (hR : IsOpen R)
    (hg : ∀ τ : Mor, X.src τ ∈ R → X.tgt τ ∈ R → g (X.tgt τ) = g (X.src τ)) (σ : Mor)
    {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) (hxR : x ∈ R) (hxR' : x' ∈ R)
    {L : ↥(orPt B x hs).T → V} {L' : ↥(orPt B x' hs').T → V} (h : P1olEv (orPt B x hs) g L)
    (h' : P1olEv (orPt B x' hs') g L') (v : ↥(orPt B x hs).T) :
    L' (E.morTx σ hx hx' hs hs' v) = L v := by
  let a := restrPt B x (EpStrongBundle.isOpen_srcSet σ) (EpStrongBundle.mem_srcSet hx) hs
  have h1 := (h.transfer a).pull (E.morIso σ) (restrPt_sub _ _ _ _)
    (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')
  let N : Set Obj := (X.sheetAt σ).tgtSet ∩ (E.morIso σ).ϕ ⁻¹' R ∩ R
  have hN : IsOpen N := ((E.morIso σ).base.isScSmoothOn.continuousOn.isOpen_inter_preimage
    (E.morIso σ).isOpen_U hR).inter hR
  have hxN : x' ∈ N := ⟨⟨EpStrongBundle.mem_tgtSet hx', by
    rw [mem_preimage, E.morIso_ϕ_eq hx hx']; exact hxR⟩, hxR'⟩
  have h2 := (h1.congr_of (g' := g) hN hxN fun y hy => by
    have e1 : X.tgt ((X.sheetAt σ).tgtInv y) = y :=
      (X.sheetAt σ).isScDiffeoOn_tgt.right_inv y hy.1.1
    have e2 := hg ((X.sheetAt σ).tgtInv y) hy.1.2 (e1.symm ▸ hy.2)
    rw [e1] at e2
    exact e2).transfer (orPt B x' hs')
  let q := (E.morIso σ).mpullPt a (restrPt_sub _ _ _ _) (EpStrongBundle.mem_tgtSet hx')
    (E.morIso_ϕ_eq hx hx')
  refine (congrFun (h'.unique h2) _).trans ?_
  have k1 := (q.transferT (orPt B x' hs')).symm_apply_apply ((orPt B x hs).transferT a v)
  have k2 := ((orPt B x hs).transferT a).symm_apply_apply v
  exact congrArg L ((congrArg (a.transferT (orPt B x hs)) k1).trans k2)

variable {E} {f : Obj → W} {S : Type} (j : V → V → V) (T : S → Obj → V)
  (JKx : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K)

/-- **Local data at `x₀` for the evaluations `T_z`**: complex linear operators over a ball of a chart
with full fibres at `x₀` such that at the smooth points `y` of the ball the derivatives `dT_z(y)`
separate the points of `T_yX`, satisfy `dT_z(y)(J_y v) = j_{T_z(y)}(dT_z(y) v)`, and the structure
`I_y` is `JKx_y` read in the chart. -/
structure P1olAt (x₀ : Obj) where
  c : StrongBundleChart X.PObj P
  hc : B.IsChart c
  mem : x₀ ∈ c.φ.source
  ρ : ℝ
  ρ_pos : 0 < ρ
  D : P1olLocal c f (c.φ x₀) ρ
  /-- The derivatives of the evaluations. -/
  de : S → c.φ.model.E 0 → c.φ.model.E 0 → V
  ev : ∀ (z : S) (y : Obj) (hy : y ∈ c.φ.source) (hs : y ∈ X.PObj.smoothSet),
    c.φ y ∈ ball (c.φ x₀) ρ → P1olEv (chartPtOf c hc hy hs) (T z) fun v => de z (c.φ y) v.1
  inj : ∀ (y : Obj), y ∈ c.φ.source → y ∈ X.PObj.smoothSet → c.φ y ∈ ball (c.φ x₀) ρ →
    ∀ v v', (∀ z, de z (c.φ y) v = de z (c.φ y) v') → v = v'
  dJ : ∀ (z : S) (y : Obj), y ∈ c.φ.source → y ∈ X.PObj.smoothSet → c.φ y ∈ ball (c.φ x₀) ρ →
    ∀ v, de z (c.φ y) (D.J (c.φ y) v) = j (T z y) (de z (c.φ y) v)
  hK : ∀ (y : Obj) (hy : y ∈ c.φ.source) (hs : y ∈ X.PObj.smoothSet), c.φ y ∈ ball (c.φ x₀) ρ →
    ∀ k k' : ↥(chartPtOf c hc hy hs).K, k'.1 = D.I (c.φ y) k.1 →
      JKx y hs ((chartPtOf c hc hy hs).transferK (orPt B y hs) k) =
        (chartPtOf c hc hy hs).transferK (orPt B y hs) k'

variable {j T JKx}

/-- `J` satisfies `dT_z(x)(J v) = j(dT_z(x) v)` for all `z`. -/
def P1olIsJ (j : V → V → V) (T : S → Obj → V) (x : Obj) (hs : x ∈ X.PObj.smoothSet)
    (JT : ↥(orPt B x hs).T → ↥(orPt B x hs).T) : Prop :=
  ∀ (z : S) (L : ↥(orPt B x hs).T → V), P1olEv (orPt B x hs) (T z) L →
    ∀ v, L (JT v) = j (T z x) (L v)

/-- The derivatives of the evaluations at a point of the ball, in the chosen chart point. -/
theorem P1olAt.ev_orPt {x₀ : Obj} (A : P1olAt (f := f) j T JKx x₀) {y : Obj}
    (hy : y ∈ A.c.φ.source) (hs : y ∈ X.PObj.smoothSet) (hb : A.c.φ y ∈ ball (A.c.φ x₀) A.ρ)
    (z : S) : P1olEv (orPt B y hs) (T z) fun w =>
      A.de z (A.c.φ y) ((orPt B y hs).transferT (chartPtOf A.c A.hc hy hs) w).1 :=
  (A.ev z y hy hs hb).transfer (orPt B y hs)

/-- The derivatives of the evaluations separate the points of `T_yX`. -/
theorem P1olAt.sep {x₀ : Obj} (A : P1olAt (f := f) j T JKx x₀) {y : Obj}
    (hy : y ∈ A.c.φ.source) (hs : y ∈ X.PObj.smoothSet) (hb : A.c.φ y ∈ ball (A.c.φ x₀) A.ρ)
    {w w' : ↥(orPt B y hs).T}
    (h : ∀ (z : S) (L : ↥(orPt B y hs).T → V), P1olEv (orPt B y hs) (T z) L → L w = L w') :
    w = w' :=
  ((orPt B y hs).transferT (chartPtOf A.c A.hc hy hs)).injective
    (Subtype.ext (A.inj y hy hs hb _ _ fun z => h z _ (A.ev_orPt hy hs hb z)))

/-- **A structure with the evaluation property is `J_y` read in the chart.** -/
theorem P1olAt.read {x₀ : Obj} (A : P1olAt (f := f) j T JKx x₀) {y : Obj}
    (hy : y ∈ A.c.φ.source) (hs : y ∈ X.PObj.smoothSet) (hb : A.c.φ y ∈ ball (A.c.φ x₀) A.ρ)
    {JT : ↥(orPt B y hs).T →L[ℝ] ↥(orPt B y hs).T} (hJ : P1olIsJ (B := B) j T y hs JT) :
    P1olRead A.hc A.D hy hs (orPt B y hs) JT (JKx y hs) := by
  refine ⟨fun v v' h => A.sep hy hs hb fun z L hL => ?_, A.hK y hy hs hb⟩
  rw [hJ z L hL, hL.unique (A.ev_orPt hy hs hb z)]
  have e : ∀ w : ↥(chartPtOf A.c A.hc hy hs).T, (orPt B y hs).transferT (chartPtOf A.c A.hc hy hs)
      ((chartPtOf A.c A.hc hy hs).transferT (orPt B y hs) w) = w := fun w =>
    ((chartPtOf A.c A.hc hy hs).transferT (orPt B y hs)).symm_apply_apply w
  simp only [e]
  rw [h]
  exact (A.dJ z y hy hs hb v.1).symm

/-- **There is a structure with the evaluation property**, complex linear operators included. -/
theorem P1olAt.exists_J {x₀ : Obj} (A : P1olAt (f := f) j T JKx x₀) (hs : x₀ ∈ X.PObj.smoothSet)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) :
    ∃ JT : ↥(orPt B x₀ hs).T →L[ℝ] ↥(orPt B x₀ hs).T, P1olIsJ (B := B) j T x₀ hs JT ∧
      (∀ v, JT (JT v) = -v) ∧
      ∃ L ∈ (orPt B x₀ hs).linSet f, ∀ v, L (JT v) = JKx x₀ hs (L v) := by
  have hb : A.c.φ x₀ ∈ ball (A.c.φ x₀) A.ρ := mem_ball_self A.ρ_pos
  have hsm : A.c.φ x₀ ∈ A.c.φ.model.E.smooth :=
    (MPolyfold.mem_smoothSet_iff A.c.isChart A.mem).1 hs
  let q := chartPtOf A.c A.hc A.mem hs
  let JT₀ := p1okRT q (p1ol_full_pT q A.D.full) (A.D.J (A.c.φ x₀))
  let JK₀ := p1okRK q (p1ol_full_pK q A.D.full) (A.D.I (A.c.φ x₀))
  have sT : ∀ v, JT₀ (JT₀ v) = -v := p1okRT_sq _ _ (A.D.J_sq _ hb hsm)
  obtain ⟨L, hL, hLJ⟩ := A.D.ex_at A.hc hf hsec A.mem hs hb (JT := JT₀) (JK := JK₀)
    (fun _ => rfl) fun _ => rfl
  obtain ⟨L', hL', hLJ'⟩ := p1ok_transfer_mem q (orPt B x₀ hs) hf hs hL hLJ
  have eK : p1ohCj (q.transferK (orPt B x₀ hs)) JK₀ = JKx x₀ hs :=
    ContinuousLinearMap.ext fun k => by
      obtain ⟨k, rfl⟩ := (q.transferK (orPt B x₀ hs)).surjective k
      rw [p1ohCj_apply]
      exact (A.hK x₀ A.mem hs hb k (JK₀ k) rfl).symm
  refine ⟨p1ohCj (q.transferT (orPt B x₀ hs)) JT₀, fun z M hM v => ?_, p1ohCj_sq _ sT, L', hL',
    eK ▸ hLJ'⟩
  obtain ⟨v, rfl⟩ := (q.transferT (orPt B x₀ hs)).surjective v
  have e : ∀ w : ↥q.T, (orPt B x₀ hs).transferT q (q.transferT (orPt B x₀ hs) w) = w := fun w =>
    (q.transferT (orPt B x₀ hs)).symm_apply_apply w
  rw [p1ohCj_apply, hM.unique (A.ev_orPt A.mem hs hb z)]
  change A.de z _ ((orPt B x₀ hs).transferT q (q.transferT (orPt B x₀ hs) (JT₀ v))).1 =
    j _ (A.de z _ ((orPt B x₀ hs).transferT q (q.transferT (orPt B x₀ hs) v)).1)
  rw [e, e]
  exact A.dJ z x₀ A.mem hs hb v.1

/-- **Complex structures over `R` from invariant evaluations** `T_z : R → V`: on `T_xX` the
structure with `dT_z(x)(J v) = j_{T_z(x)}(dT_z(x) v)`.  At every smooth point of `R` there are local
data for it. -/
theorem p1ol_exists_cxStr {R : Set Obj} (hR : IsOpen R) (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough)
    (hT : ∀ (z : S) (τ : Mor), X.src τ ∈ R → X.tgt τ ∈ R → T z (X.tgt τ) = T z (X.src τ))
    (hK2 : ∀ x hs, x ∈ R → ∀ k, JKx x hs (JKx x hs k) = -k)
    (hKm : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R →
      x' ∈ R → ∀ k, E.morKx σ hx hx' hs hs' (JKx x hs k) = JKx x' hs' (E.morKx σ hx hx' hs hs' k))
    (hA : ∀ x, x ∈ R → x ∈ X.PObj.smoothSet → Nonempty (P1olAt (f := f) j T JKx x)) :
    ∃ 𝒦 : P1ohCxStr E f R, 𝒦.JK = JKx ∧
      (∀ x hs, x ∈ R → P1olIsJ (B := B) j T x hs (𝒦.JT x hs)) ∧
      ∀ x, x ∈ R → x ∈ X.PObj.smoothSet → P1olLoc 𝒦 x := by
  classical
  let JT : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T :=
    fun x hs => if hx : x ∈ R then ((hA x hx hs).some.exists_J hs hf hsec).choose else 0
  have hJT : ∀ x hs (hx : x ∈ R),
      JT x hs = ((hA x hx hs).some.exists_J hs hf hsec).choose := fun x hs hx => dif_pos hx
  have hJ : ∀ x hs, x ∈ R → P1olIsJ (B := B) j T x hs (JT x hs) := fun x hs hx => by
    rw [hJT x hs hx]; exact ((hA x hx hs).some.exists_J hs hf hsec).choose_spec.1
  refine ⟨⟨JT, JKx, fun x hs hx => ?_, hK2, fun x hs hx => ?_, ?_, hKm⟩, rfl, hJ, ?_⟩
  · rw [hJT x hs hx]; exact ((hA x hx hs).some.exists_J hs hf hsec).choose_spec.2.1
  · obtain ⟨L, hL, hLJ⟩ := ((hA x hx hs).some.exists_J hs hf hsec).choose_spec.2.2
    refine ⟨L, hL, ?_⟩
    rw [hJT x hs hx]
    exact p1oh_scPlus_of_cx (orPt B x hs) hs (hK2 x hs hx) hLJ
  · intro σ x x' hx hx' hs hs' hxR hxR' v
    have A := (hA x' hxR' hs').some
    have A₀ := (hA x hxR hs).some
    refine A.sep A.mem hs' (mem_ball_self A.ρ_pos) fun z L hL => ?_
    have hL₀ := A₀.ev_orPt A₀.mem hs (mem_ball_self A₀.ρ_pos) z
    have k := p1olEv_mor E hR (hT z) σ hx hx' hs hs' hxR hxR' hL₀ hL
    rw [hJ x' hs' hxR' z L hL, k, k, hJ x hs hxR z _ hL₀]
    congr 1
    have := hT z σ (hx ▸ hxR) (hx' ▸ hxR')
    rw [hx, hx'] at this
    exact this.symm
  · intro x hx hs
    have A := (hA x hx hs).some
    exact ⟨A.c, A.hc, A.ρ, A.D, A.mem, A.ρ_pos, fun y hy hsy hb hyR =>
      A.read hy hsy hb (hJ y hsy hyR)⟩

/-- **The complex orientation over `R`**: continuous if it is so near the smooth points of `R`, and
invariant under the morphisms between points of `R`. -/
theorem p1ol_family_gen {R : Set Obj} (hF : E.IsScFredholmSectionFunctor f)
    (hsec : B.HasScPlusSectionsThrough) (L : LocalTransport X.PObj fun x hs => Orx f hF.2 x hs)
    (hR : IsOpen R) (𝒦 : P1ohCxStr E f R)
    (hc : ∀ x ∈ R, x ∈ X.PObj.smoothSet → P1olContG hF L 𝒦 x) :
    ∃ o : ∀ y (hs : y ∈ X.PObj.smoothSet), Orx f hF.2 y hs,
      (∀ (y : Obj) (hy : y ∈ R) (hs : y ∈ X.PObj.smoothSet) h,
        o y hs = p1ohOr (orPt B y hs) hF.2 (𝒦.JT_sq y hs hy) (𝒦.JK_sq y hs hy) h) ∧
      IsContOrOn L R o ∧
      ∀ (φ : Mor) {x x' : Obj} (hx : X.src φ = x) (hx' : X.tgt φ = x')
        (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet), x ∈ R → x' ∈ R →
        E.orMor hF hsec φ hx hx' hs hs' (o x hs) = o x' hs' := by
  obtain ⟨o, ho, hinv⟩ := p1oh_exists_family hF hsec 𝒦
  have hv : ∀ (y : Obj) (hy : y ∈ R) (hs : y ∈ X.PObj.smoothSet) h,
      o y hs = p1ohOr (orPt B y hs) hF.2 (𝒦.JT_sq y hs hy) (𝒦.JK_sq y hs hy) h := by
    intro y hy hs h
    obtain ⟨T, hT, hTJ⟩ := id h
    exact (p1ohOr_eq_iff (orPt B y hs) _ (𝒦.JT_sq y hs hy) (𝒦.JK_sq y hs hy) h hT hTJ _).2
      (ho y hs hy T hT hTJ)
  refine ⟨o, hv, isContOrOn_of_local_or hR fun x hx hxs => ?_, hinv⟩
  obtain ⟨U, hxU, o', ho', he⟩ := hc x hx hxs
  refine ⟨U ∩ R, ⟨hxU, hx⟩, ?_⟩
  refine (ho'.mono_or (ho'.1.inter hR) inter_subset_left).congr_or fun y hy hs => ?_
  have h := p1ok_ex_cx 𝒦 y hs hy.2
  exact (he y hy.1 hy.2 hs h).trans (hv y hy.2 hs h).symm

end Ep

/-! ## 3. The model -/

open Polyfold.GroupoidalCategory
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "MX" => p1ohMX D In h322 N hT
local notation "SM" => p1okSm D In h322 N hT
local notation "RR" => p1ohR D In h322 N hT

/-- **`𝒦` and `𝒥` agree at the unperturbed maps `(p, 0)`** of the smooth chart. -/
def P1olAgreeMz (𝒥 : P1okCxT D In h322 N hT k' δ') (𝒦 : P1olCxT D In h322 N hT k' δ') : Prop :=
  ∀ (p : p1Conf3) (hs : p1ohMz D In h322 N hT p ∈ (MX).X.PObj.smoothSet),
    𝒦.JT _ hs = 𝒥.JT _ hs ∧ 𝒦.JK _ hs = 𝒥.JK _ hs

variable (J : ∀ i (x : (p1gbΨ D In h322 i).O),
    (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
  (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v))

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The orientation over the glued points from local data and the values at `(p, 0)`**: if at
every smooth glued point there are local data for `𝒦`, and `𝒦` agrees at the points `(p, 0)` with
the complex structures `j ⊕ C_ξ⁻¹ j C_ξ`, `ζ ↦ -ζ ∘ j`, then `P1ohGlued`.  No agreement is asked at
the points `(p, ξ)`, `ξ ≠ 0`. -/
theorem p1ol_glued_of_loc (𝒦 : P1olCxT D In h322 N hT k' δ')
    (ha : P1olAgreeMz D In h322 N hT k' δ'
      (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) 𝒦)
    (hl : ∀ x ∈ RR, x ∈ (MX).X.PObj.smoothSet → P1olLoc 𝒦 x) :
    P1ohGlued D In h322 N hT k' δ' := by
  obtain ⟨o, h1, h2, h3⟩ := p1ol_family_gen (dbarFunctor_mem_fredholm
      (p1gb_crProps D In h322 hT (p1gbAll_chartCR N) k' δ'))
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough
    (p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
      (p1ori_fredholmTame D In h322 N hT k' δ'))
    (p1oh_thin D In h322 N hT).isOpen 𝒦 (fun x hx hs =>
      p1ol_contG _ (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
        (p1ori_fredholmTame D In h322 N hT k' δ') 𝒦 hs (hl x hx hs))
  refine ⟨o, h2, h3, fun osm hosm p hs => ?_⟩
  have hsm := p1ohMz_mem D In h322 N hT p
  have hR := p1oh_sm_subset D In h322 N hT hsm
  obtain ⟨eT, eK⟩ := ha p hs
  have hex := p1ok_ex_cx (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) _ hs hsm
  exact (h1 _ hR hs (p1ok_ex_cx 𝒦 _ hs hR)).trans ((p1ol_or_congr _ _ eT eK _ _ _ _ _ hex).trans
    (p1okCxSm_mz D In h322 N hT k' δ' J hJ p hs osm (hosm p) hex))

end Model

end GWMemoir
