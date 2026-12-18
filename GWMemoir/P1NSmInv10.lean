import GWMemoir.P1NSmInv9

/-!
# The chart map `N_s → Ψ_sm` from a forward and an inverse local form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) with
Theorem 2.55 (p. 56), for the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

## The two halves of `P1nstScLoc`

For uniformizers `Ψ`, `Ψ₀` with trivial groups (`GWMemoir.P1NSmTo2`):

* `P1nstFwdLoc Ψ Ψ₀`: near every point `q₀` of the overlap `V`, `τ` agrees on `V` with a map
  sc-smooth on an open `U ∋ q₀` (the form of `p1nst_fwd_local`);
* `P1nstInvLoc Ψ Ψ₀`: near every point `τ(q₀)`, there is a map `G`, sc-smooth on an open
  `Z ∋ τ(q₀)`, with values in `V` and `τ ∘ G = id` on `Z`;
* **`p1nst_scLoc_of_fwd_inv`**: if `V` is open, the two give `P1nstScLoc Ψ Ψ₀`.  On
  `W = U ∩ V ∩ F⁻¹(Z)` the map `τ` is `F`; `G ∘ τ = id` on `W` because `τ` is injective on `V`
  (`p1nstTau_injOn`), and `τ(W) = Z ∩ G⁻¹(W)` is open.
* Witnesses: a chart with itself (`p1nst_fwdLoc_self`, `p1nst_invLoc_self`,
  `p1nst_scLoc_of_fwd_inv_witness`).

## The inverse half for `N_s` and `Ψ_sm`: the gluing identity

For `q = (a, η)` of `N_s` with `0 < |a| < 1/2` and `z = (p, ξ)` of `Ψ_sm`
(**`p1nst_tau_iff_gl`**): `q ∈ V` and `τ(q) = z` iff the glued map `G = ⊕_a exp_{u₀}(η)`
satisfies

  `G(Θ_a y) = M_c⁻¹(M_p(ex_id(ξ)(y)))`   for every `y ∈ S²`,

with `Θ_a = M_{c(a)}⁻¹ ∘ M_{W(a)}` (`p1nsTh`).  So `P1nstInvLoc N_s Ψ_sm` is the statement that
near every `τ(q₀)` the point `(a, η)` with `a = α(p, ξ)` (`GWMemoir.P1NSmInv9`) and `η` solving
the gluing identity is an sc-smooth function of `(p, ξ)` with values in `O`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The two halves of the local form -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

variable (Φ Φ₀ : (t4gCat Ob haut).Uniformizer)

/-- **The forward local form**: near every point of the overlap, `τ` agrees on the overlap with
a map sc-smooth on a neighbourhood. -/
def P1nstFwdLoc [Nonempty Φ₀.O] : Prop :=
  ∀ q₀ ∈ p1nstV Φ Φ₀, ∃ U : Set Φ.O, IsOpen U ∧ q₀ ∈ U ∧ ∃ F : Φ.O → Φ₀.O,
    Φ.P.IsScSmoothOn Φ₀.P F U ∧ ∀ q ∈ U ∩ p1nstV Φ Φ₀, F q = p1nstTau Φ Φ₀ q

/-- **The inverse local form**: near every `τ(q₀)`, a map sc-smooth on a neighbourhood, with
values in the overlap, which `τ` inverts from the left. -/
def P1nstInvLoc [Nonempty Φ₀.O] : Prop :=
  ∀ q₀ ∈ p1nstV Φ Φ₀, ∃ Z : Set Φ₀.O, IsOpen Z ∧ p1nstTau Φ Φ₀ q₀ ∈ Z ∧ ∃ G : Φ₀.O → Φ.O,
    Φ₀.P.IsScSmoothOn Φ.P G Z ∧ ∀ z ∈ Z, G z ∈ p1nstV Φ Φ₀ ∧ p1nstTau Φ Φ₀ (G z) = z

variable {Φ Φ₀}

/-- **`P1nstScLoc` from the forward and the inverse local forms**, when the overlap is open. -/
theorem p1nst_scLoc_of_fwd_inv [Nonempty Φ₀.O] [Subsingleton Φ.G]
    (hV : IsOpen (p1nstV Φ Φ₀)) (hF : P1nstFwdLoc Φ Φ₀) (hI : P1nstInvLoc Φ Φ₀) :
    P1nstScLoc Φ Φ₀ := by
  intro q₀ hq₀
  obtain ⟨U, hUo, hq₀U, F, hFs, hFτ⟩ := hF q₀ hq₀
  obtain ⟨Z, hZo, hτZ, G, hGs, hGZ⟩ := hI q₀ hq₀
  set V := p1nstV Φ Φ₀
  set τ := p1nstTau Φ Φ₀
  set W := (U ∩ V) ∩ F ⁻¹' Z with hW
  have hWo : IsOpen W :=
    (hFs.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hUo.inter hV) hZo
  have hWV : W ⊆ V := fun q hq => hq.1.2
  have hτW : ∀ q ∈ W, τ q ∈ Z := fun q hq => by
    rw [← hFτ q hq.1]
    exact hq.2
  have hGτ : ∀ q ∈ W, G (τ q) = q := fun q hq =>
    p1nstTau_injOn (hGZ _ (hτW q hq)).1 (hWV hq) (hGZ _ (hτW q hq)).2
  have himg : τ '' W = Z ∩ G ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hτW q hq, by change G (τ q) ∈ W; rw [hGτ q hq]; exact hq⟩
    · rintro ⟨hz, hGz⟩
      exact ⟨G z, hGz, (hGZ z hz).2⟩
  have himgo : IsOpen (τ '' W) := by
    rw [himg]
    exact hGs.continuousOn.isOpen_inter_preimage hZo hWo
  refine ⟨W, G, ⟨⟨hq₀U, hq₀⟩, ?_⟩, hWV, ?_⟩
  · change F q₀ ∈ Z
    rw [hFτ q₀ ⟨hq₀U, hq₀⟩]
    exact hτZ
  refine ⟨(hFs.mono hWo fun q hq => hq.1.1).congr fun q hq => hFτ q hq.1,
    hGs.mono himgo fun z hz => (himg ▸ hz).1, fun q hq => ⟨q, hq, rfl⟩, ?_, hGτ, ?_⟩
  · intro z hz
    exact (himg ▸ hz).2
  · intro z hz
    exact (hGZ z (himg ▸ hz).1).2

/-- **Witness for `P1nstFwdLoc`**: a chart with a trivial group and itself. -/
theorem p1nst_fwdLoc_self [Nonempty Φ.O] [Subsingleton Φ.G] : P1nstFwdLoc Φ Φ := by
  intro q₀ _
  exact ⟨univ, isOpen_univ, mem_univ _, id, MPolyfold.isScSmoothMap_id,
    fun q _ => (p1nstTau_self q).symm⟩

/-- **Witness for `P1nstInvLoc`**: a chart with a trivial group and itself. -/
theorem p1nst_invLoc_self [Nonempty Φ.O] [Subsingleton Φ.G] : P1nstInvLoc Φ Φ := by
  intro q₀ _
  exact ⟨univ, isOpen_univ, mem_univ _, id, MPolyfold.isScSmoothMap_id,
    fun z _ => ⟨⟨z, ⟨StableMap.Iso.refl _⟩⟩, p1nstTau_self z⟩⟩

/-- **Witness for the hypotheses of `p1nst_scLoc_of_fwd_inv`**: for a chart with a trivial group
and itself the overlap is everything, hence open, and both local forms hold. -/
theorem p1nst_scLoc_of_fwd_inv_witness [Nonempty Φ.O] [Subsingleton Φ.G] :
    IsOpen (p1nstV Φ Φ) ∧ P1nstFwdLoc Φ Φ ∧ P1nstInvLoc Φ Φ := by
  refine ⟨?_, p1nst_fwdLoc_self, p1nst_invLoc_self⟩
  have e : p1nstV Φ Φ = univ := eq_univ_of_forall fun q => ⟨q, ⟨StableMap.Iso.refl _⟩⟩
  rw [e]
  exact isOpen_univ

end Gen

/-! ## 2. The gluing identity for `N_s` and `Ψ_sm` -/

section Pair

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The map of the object of `N_s` at `M_{W(a)} y` is `M_c(G(Θ_a y))`. -/
lemma p1nstU_W (q : (ΦN).O) (ha : q.down.1.1 ∈ t4kΛ) (y : S2) :
    p1nstU c β q.down (p1Mob (p1nsW s q.down.1.1) y) =
      p1Mob c (p1NGl β q.down.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD q.down.1.2))
        (p1nsTh s q.down.1.1 y)) := by
  rw [p1nsTh_eq s ha, ← p1nsW_eq s ha]
  rfl

/-- **The chart map through the gluing identity**: for `q = (a, η)` with `0 < |a| < 1/2` and
`z = (p, ξ)`, `q` lies in the overlap with `τ(q) = z` iff
`G(Θ_a y) = M_c⁻¹(M_p(ex_id(ξ)(y)))` for every `y`, `G = ⊕_a exp_{u₀}(η)`. -/
theorem p1nst_tau_iff_gl (q : (ΦN).O) (ha : q.down.1.1 ∈ t4kΛ) (z : (Φs).O) :
    (q ∈ p1nstV (ΦN) (Φs) ∧ p1nstTau (ΦN) (Φs) q = z) ↔
      ∀ y : S2, p1NGl β q.down.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD q.down.1.2))
        (p1nsTh s q.down.1.1 y) =
          p1MobInv c (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
            (p1ssXi hAs δs h0s hmonos z).1) y)) := by
  have hW : ∀ ha0 : q.down.1.1 ≠ 0, p1nstWx s q.down ha0 = p1nsW s q.down.1.1 := fun _ =>
    (p1nsW_eq s ha).symm
  constructor
  · rintro ⟨hq, rfl⟩ y
    obtain ⟨ha0, -, hex⟩ := p1nst_tau_spec s h hS h1 hN hr' hrR' h₂ hq
    rw [hex, p1nstNorm, p1Mob_p1MobInv, hW ha0, p1nstU_W s h hS h1 hN q ha, p1MobInv_p1Mob]
  · intro hgl
    have hex : ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z).1) y =
        p1nstNorm c β s q.down ha.1 z.1 y := by
      intro y
      rw [p1nstNorm, hW ha.1, p1nstU_W s h hS h1 hN q ha, hgl, p1Mob_p1MobInv,
        p1MobInv_p1Mob]
    have hξ := p1SmB_lt hAs δs h0s hmonos hrR' z.2.down
    obtain ⟨f⟩ := p1nst_iso_of_norm s h q.down ha.1 z.1 (p1ssXi hAs δs h0s hmonos z) hξ hex
    have hf : StableMap.Iso ((ΦN).obj q).1 ((Φs).obj z).1 := f
    exact ⟨⟨z, ⟨hf⟩⟩, (p1nst_tau_eq s h hS h1 hN hr' hrR' h₂ hf).symm⟩

end Pair

end GWMemoir
