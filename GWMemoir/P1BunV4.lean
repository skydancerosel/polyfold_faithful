import GWMemoir.P1BunV3

/-!
# The composition of two fibre maps at the glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

Near a glued point `x` of the overlap of two nodal charts the fibre map between the charts is the
composite of a map `A` from the fibre at `y` to the forms along sections `ξ` near the identity of
`S²`, and of a map `B` from these forms to the fibre at `τ(y)`.  The forms are read through a
fixed holomorphic `χ` and a fixed `M_p`.

* `p1bvgT p φ`: `T = M_p⁻¹ ∘ u ∘ φ⁻¹` for a stable map `u` and `φ : dom u ≅ S²`;
* `P1bvgNear χ p A α`: `T(y)` lies in the hemisphere of `χ(y)`, and the atlas `A` is adapted to
  `T ∘ χ⁻¹`; `P1bvgNear.iso`: this is invariant under isomorphisms;
* `P1bvgMod χ p A w α ζ`: `w` represents the form `ζ` along `α`; `P1bvgMod.iso`;
* `P1bvgOut`, `P1bvgIn`: the two fibre maps near a point; **`p1bvg_half`**: the local pull-back
  `P1byHalf` from them;
* **`p1bvg_exists_ambTau`**: the chart maps between retracts are near every point restrictions of
  sc-smooth maps of the ambient spaces; `p1bvg_ambTau_chart`: for two charts of a family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Forms along a stable map with domain `S²` -/

section Mod

variable {d : ℝ}

/-- `T(y) = M_p⁻¹ u(φ⁻¹ y)`. -/
def p1bvgT (p : p1Conf3) {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) : S2 → S2 :=
  fun y => p1MobInv p (α.u (φ.symm.φ y))

/-- `T(y)` lies in the hemisphere of `χ(y)`, and the atlas `A` is adapted to `T ∘ χ⁻¹`. -/
def P1bvgNear (χ : S2D) (p : p1Conf3) (A : SectionAtlas (E := E2) sphere3 ncMU)
    (α : StableMap omS2 3 3 d) : Prop :=
  ∃ φ : α.dom.Iso sphere3, (∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y)) ∧
    ∀ i, ∀ q ∈ KP, p1bvgT p φ (χ.symm ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm
      (sphere3.place (A.center i) (A.ε i) q))) ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source

/-- **`w` represents the form `ζ` along `α`**: with `T = M_p⁻¹ u φ⁻¹` and `ex(z, ξ z) = T(χ⁻¹ z)`
the blocks of `w` represent `(dM_p Γ_ξ)⁻¹ (χ⁻¹)^* φ_* ζ`. -/
def P1bvgMod (χ : S2D) (p : p1Conf3) {A : SectionAtlas (E := E2) sphere3 ncMU}
    (hA : DiscsInCharts A) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
    (w : (s2FibSc jStd hA δs h0s hmonos) 0) (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) :
    Prop :=
  ∃ φ : α.dom.Iso sphere3, (∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y)) ∧
    ∃ Ki : S2 → E2 →L[ℝ] E2,
      (∀ y, (p1bvLS p (p1bvgXi χ (p1bvgT p φ)) y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) ∧
      (∀ y, (Ki y).comp (p1bvLS p (p1bvgXi χ (p1bvgT p φ)) y) = ContinuousLinearMap.id ℝ E2) ∧
      (∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd (α.u (φ.symm.φ y)) y) ∧
      IsFormRep (A := A) (δ := δs) (h0 := h0s) (hmono := hmonos)
        (p1bu1Mz Ki (zwPull χ.symm (φ.symm.pullbackForm ζ : Form E2 sphere3))) w.1

variable {χ : S2D} {p : p1Conf3} {A : SectionAtlas (E := E2) sphere3 ncMU}
  {α β : StableMap omS2 3 3 d}

/-- `T` does not change along isomorphisms. -/
lemma p1bvgT_iso (f : α.Iso β) (φ : α.dom.Iso sphere3) :
    p1bvgT p (f.symm.φ.trans φ) = p1bvgT p φ := funext fun y =>
  congrArg (p1MobInv p) (f.comm (φ.symm.φ y))

/-- **`P1bvgNear` is invariant under isomorphisms.** -/
theorem P1bvgNear.iso (h : P1bvgNear χ p A α) (f : α.Iso β) : P1bvgNear χ p A β := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨f.symm.φ.trans φ, ?_⟩
  rw [p1bvgT_iso]
  exact ⟨h1, h2⟩

/-- **The forms along isomorphic stable maps.** -/
theorem P1bvgMod.iso {hA : DiscsInCharts A} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
    {hmonos : StrictMono δs} {w : (s2FibSc jStd hA δs h0s hmonos) 0} {ζ : Form E2 α.dom}
    (h : P1bvgMod χ p hA δs h0s hmonos w α ζ) (f : α.Iso β) :
    P1bvgMod χ p hA δs h0s hmonos w β (f.symm.φ.pullbackForm ζ) := by
  obtain ⟨φ, h1, Ki, h2, h3, h4, h5⟩ := h
  have e : ((f.symm.φ.trans φ).symm.pullbackForm (f.symm.φ.pullbackForm ζ) : Form E2 sphere3) =
      φ.symm.pullbackForm ζ := by
    have h : ((f.symm.φ.trans φ).symm.pullbackForm (f.symm.φ.pullbackForm ζ) : Form E2 sphere3) =
        φ.symm.pullbackForm (f.φ.pullbackForm (f.symm.φ.pullbackForm ζ)) :=
      NodalSurface.Iso.pullbackForm_trans φ.symm f.φ _
    rw [h, pullbackForm_trans_symm]
  refine ⟨f.symm.φ.trans φ, ?_⟩
  rw [p1bvgT_iso]
  refine ⟨h1, Ki, h2, h3, fun y => ?_, ?_⟩
  · rw [e]
    have h : β.u ((f.symm.φ.trans φ).symm.φ y) = α.u (φ.symm.φ y) := f.comm (φ.symm.φ y)
    rw [h]
    exact h4 y
  · rw [e]; exact h5

end Mod

/-! ## 2. The two fibre maps and their composition -/

section Half

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (Φ : P1FibFam V)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)} (Φ' : P1FibFam V')
  {d : ℝ} (ob : ULift.{1} O → StableMap omS2 3 3 d) (ob' : ULift.{1} O' → StableMap omS2 3 3 d)
  (Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop)
  (Rp' : ∀ y : ULift.{1} O', p1fLU Φ' y.down.1.1 → Form E2 (ob' y).dom → Prop)
  (χ : S2D) (p : p1Conf3) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **The fibre map to the forms along sections near the identity**, near `x`. -/
def P1bvgOut (x : ULift.{1} O) : Prop :=
  ∃ (G : Set ((parDom V W) 0)) (L : (parDom V W) 0 → Φ.X 0 →L[ℝ] (s2FibSc jStd hA δs h0s hmonos) 0),
    IsOpen G ∧ x.down.1 ∈ G ∧ P1BvFib G L ∧
    ∀ y : ULift.{1} O, y.down.1 ∈ G → ∀ v ζ, Rp y v ζ →
      P1bvgMod χ p hA δs h0s hmonos (L y.down.1 v.1.down) (ob y) ζ

/-- **The fibre map from the forms along sections near the identity**, near `x`. -/
def P1bvgIn (x : ULift.{1} O') : Prop :=
  ∃ (G : Set ((parDom V' W') 0))
    (L : (parDom V' W') 0 → (s2FibSc jStd hA δs h0s hmonos) 0 →L[ℝ] Φ'.X 0),
    IsOpen G ∧ x.down.1 ∈ G ∧ P1BvFib G L ∧
    ∀ y : ULift.{1} O', y.down.1 ∈ G → ∀ w ζ, P1bvgMod χ p hA δs h0s hmonos w (ob' y) ζ →
      Φ'.P y.down.1.1 0 (L y.down.1 w) = L y.down.1 w ∧
      ∀ v : p1fLU Φ' y.down.1.1, v.1.down = L y.down.1 w → Rp' y v ζ

variable {Φ Φ' ob ob' Rp Rp' χ p hA δs h0s hmonos}

/-- **The local pull-back from the two fibre maps.** -/
theorem p1bvg_half {τ : ULift.{1} O → ULift.{1} O'} {S : Set (ULift.{1} O)} {x : ULift.{1} O}
    (hτ : ∃ (G : Set ((parDom V W) 0)) (f : (parDom V W) 0 → (parDom V' W') 0),
      IsOpen G ∧ x.down.1 ∈ G ∧ IsScSmooth G f ∧
      ∀ y ∈ S, y.down.1 ∈ G → f y.down.1 = (τ y).down.1) (hx : x ∈ S)
    (hex : ∀ y v, ∃ ζ, Rp y v ζ)
    (hiso : ∀ y ∈ S, Nonempty ((ob y).Iso (ob' (τ y))))
    (h1 : P1bvgOut Φ ob Rp χ p hA δs h0s hmonos x)
    (h2 : P1bvgIn Φ' ob' Rp' χ p hA δs h0s hmonos (τ x)) :
    P1byHalf Φ Φ' τ S (fun y y' t => ∀ (f : (ob y).Iso (ob' y')) v ζ, Rp y v ζ →
      Rp' y' (t v) (f.symm.φ.pullbackForm ζ)) x := by
  obtain ⟨G₀, f, hG₀, hx₀, hf, hfy⟩ := hτ
  obtain ⟨G₁, L₁, hG₁, hx₁, hL₁, H₁⟩ := h1
  obtain ⟨G₂, L₂, hG₂, hx₂, hL₂, H₂⟩ := h2
  set G := G₁ ∩ (G₀ ∩ f ⁻¹' G₂) with hGdef
  have hGo : IsOpen G :=
    hG₁.inter ((hf.isSc1.isSc0.continuousOn_base).isOpen_inter_preimage hG₀ hG₂)
  have hxG : x.down.1 ∈ G := ⟨hx₁, hx₀, by rw [mem_preimage, hfy x hx hx₀]; exact hx₂⟩
  have hfG : IsScSmooth G f := hf.of_subset (relOpen_of_isOpen hGo).isScDomain fun u hu => hu.2.1
  refine p1by_half_of_fib hGo hxG
    ((p1by_fib_pre hGo hG₂ hfG (fun u hu => hu.2.2) hL₂).comp hGo (hL₁.mono hGo inter_subset_left))
    fun y hy hyG y' hyy => ?_
  subst hyy
  have e : f y.down.1 = (τ y).down.1 := hfy y hy hyG.2.1
  have hy2 : (τ y).down.1 ∈ G₂ := by rw [← e]; exact hyG.2.2
  have key : ∀ (g : (ob y).Iso (ob' (τ y))) v ζ, Rp y v ζ →
      Φ'.P (τ y).down.1.1 0 (L₂ (f y.down.1) (L₁ y.down.1 v.1.down)) =
        L₂ (f y.down.1) (L₁ y.down.1 v.1.down) ∧
      ∀ v' : p1fLU Φ' (τ y).down.1.1, v'.1.down = L₂ (f y.down.1) (L₁ y.down.1 v.1.down) →
        Rp' (τ y) v' (g.symm.φ.pullbackForm ζ) := fun g v ζ hv => by
    rw [e]
    exact H₂ (τ y) hy2 _ _ ((H₁ y hyG.1 v ζ hv).iso g)
  refine ⟨fun ζ hζ => ?_, fun t ht g v ζ hv => (key g v ζ hv).2 _ (ht v)⟩
  obtain ⟨g⟩ := hiso y hy
  let v : p1fLU Φ y.down.1.1 := ⟨⟨ζ⟩, (p1f_mem_LU Φ).2 hζ⟩
  obtain ⟨ζ', hv⟩ := hex y v
  exact (key g v ζ' hv).1

end Half

/-! ## 3. Chart maps between retracts -/

section Amb

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}

/-- **An sc-smooth map between the M-polyfolds of two retracts is near every point the
restriction of an sc-smooth map of the ambient space.** -/
theorem p1bvg_exists_ambTau (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O)
    (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O')
    {τ : ULift.{1} O → ULift.{1} O'} {S : Set (ULift.{1} O)}
    (h : (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') τ S) {x : ULift.{1} O} (hx : x ∈ S) :
    ∃ (G : Set ((parDom V W) 0)) (f : (parDom V W) 0 → (parDom V' W') 0),
      IsOpen G ∧ x.down.1 ∈ G ∧ IsScSmooth G f ∧
      ∀ y : ULift.{1} O, y.down.1 ∈ G → y ∈ S ∧ f y.down.1 = (τ y).down.1 := by
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have hc' : (saUPolyR hO' o₀').IsChart (saURetractChart hO' o₀') :=
    (saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)
  have h1 := h.smooth _ _ hc hc' S h.isOpen (fun y hy => ⟨hy, mem_univ _⟩) fun _ _ => mem_univ _
  obtain ⟨R, hR⟩ := id hO
  have hinj : Topology.IsInducing fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨S₁, hS₁o, hS₁⟩ := hinj.isOpen_iff.1 h.isOpen
  have hmem : ∀ y : ULift.{1} O, y ∈ S ↔ y.down.1 ∈ S₁ := fun y => by rw [← hS₁]; rfl
  have hret : (R.restrict hS₁o).retract = (saURetractChart hO o₀) '' S := by
    rw [R.restrict_retract, hR]
    ext u
    constructor
    · rintro ⟨hu, hu1⟩
      exact ⟨⟨⟨u, hu⟩⟩, (hmem ⟨⟨u, hu⟩⟩).2 hu1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.down.2, (hmem y).1 hy⟩
  have h2 := h1.comp_isScSmooth (R.restrict hS₁o) hret
  have hUo : IsOpen (R.restrict hS₁o).U := by
    obtain ⟨U', hU', e⟩ := (R.restrict hS₁o).relOpen.relOpen
    have e' : (R.restrict hS₁o).U = U' := e.trans (by rw [univ_prod_univ, inter_univ])
    rw [e']
    exact hU'
  have hfix : ∀ y : ULift.{1} O, R y.down.1 = y.down.1 := fun y => by
    refine R.apply_eq_self_of_mem_retract ?_
    rw [hR]; exact y.down.2
  have hOU : ∀ y : ULift.{1} O, y.down.1 ∈ R.U := fun y =>
    R.retract_subset (by rw [hR]; exact y.down.2)
  refine ⟨_, _, hUo, ⟨hOU x, ?_⟩, h2, fun y hy => ?_⟩
  · rw [mem_preimage, hfix]; exact (hmem x).1 hx
  · have hyS : y ∈ S := (hmem y).2 (by
      have h := hy.2
      rw [mem_preimage, hfix] at h
      exact h)
    refine ⟨hyS, ?_⟩
    have e : (saURetractChart hO o₀).symm (R y.down.1) = y := by
      rw [hfix y]
      exact (saURetractChart hO o₀).toPartialEquiv.left_inv (mem_univ y)
    exact congrArg (fun z : ULift.{1} O => (τ z).down.1) e

/-- The hypothesis on the chart map in `p1bvg_half`. -/
theorem p1bvg_amb_of (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O)
    (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O')
    {τ : ULift.{1} O → ULift.{1} O'} {S' : Set (ULift.{1} O)} {x : ULift.{1} O}
    (h : ∃ S : Set (ULift.{1} O), x ∈ S ∧ (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') τ S) :
    ∃ (G : Set ((parDom V W) 0)) (f : (parDom V W) 0 → (parDom V' W') 0),
      IsOpen G ∧ x.down.1 ∈ G ∧ IsScSmooth G f ∧
      ∀ y ∈ S', y.down.1 ∈ G → f y.down.1 = (τ y).down.1 := by
  obtain ⟨S, hxS, h⟩ := h
  obtain ⟨G, f, h1, h2, h3, h4⟩ := p1bvg_exists_ambTau hO o₀ hO' o₀' h hxS
  exact ⟨G, f, h1, h2, h3, fun y _ hy => (h4 y hy).2⟩

end Amb

/-! ## 4. The charts of a family -/

section Chart

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

include In h322 in
/-- The chart map between two charts of a family is sc-smooth near every point of the overlap. -/
theorem p1bvg_tau_smooth {i i' : P1GIdx nN nT nC} (hii : i ≠ i') {x : (p1g2Psi D i).O}
    (hx : x ∈ p1bz8V D i i') :
    ∃ S : Set (p1g2Psi D i).O, x ∈ S ∧
      (p1g2Psi D i).P.IsScSmoothOn (p1g2Psi D i').P (p1bz8Tau D i i') S := by
  obtain ⟨z, ⟨f⟩⟩ := hx
  obtain ⟨S, τ, g, hS, hxS, -, hiso, hd⟩ := p1g2_hL In i i' hii (t4gTr x z f)
  refine ⟨S, hxS, hd.isScSmoothOn.congr fun q hq => ?_⟩
  exact (p1bz8_tau_eq (In := In) (h322 := h322) ((p1bt_rel_iff q (τ q)).2 (hiso q hq))).symm

end Chart

section Retr

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

lemma p1bvg_hON (s : Fin 3) (j : Fin nN) :
    IsScRetract (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) (univ ×ˢ univ)
      (p1gb10O D s j) :=
  p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
    (D.rN s j)

lemma p1bvg_hOT (j : Fin nT) :
    IsScRetract (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) (univ ×ˢ univ)
      (p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)) :=
  p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j)

lemma p1bvg_hOC (s : Fin 3) (j : Fin nC) :
    IsScRetract (parDom (ℂ × ℂ) (ntEuSc D.CC)) (univ ×ˢ univ)
      (p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) :=
  p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j)

variable {D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

include In h322 in
example (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC) (x : (p1g2Psi D (.N s j)).O)
    (hx : x ∈ p1bz8V D (.N s j) (.C s' j')) :=
  p1bvg_amb_of (S' := p1bz8V D (.N s j) (.C s' j')) (p1bvg_hON D s j) _ (p1bvg_hOC D s' j') _
    (p1bvg_tau_smooth In h322 (by simp) hx)

include In h322 in
example (s : Fin 3) (j : Fin nT) (s' : Fin 3) (j' : Fin nC) (x : (p1g2Psi D (.T j)).O)
    (hx : x ∈ p1bz8V D (.T j) (.C s' j')) :=
  p1bvg_amb_of (S' := p1bz8V D (.T j) (.C s' j')) (p1bvg_hOT D j) _ (p1bvg_hOC D s' j') _
    (p1bvg_tau_smooth In h322 (by simp) hx)

end Retr

end GWMemoir
