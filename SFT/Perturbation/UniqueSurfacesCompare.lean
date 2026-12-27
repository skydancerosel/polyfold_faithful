import SFT.Perturbation.UniqueSurfacesPair
import SFT.Perturbation.UniqueSurfacesPartial

/-!
# Decompositions with prescribed parameters of the discs

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 4 (a)–(c), (e).

Let `d_b` be fields of discs near the pieces `b`. In the charts `X_b` the normalized coordinates of `d_b` at the member `q` are `υ e^σ ζ exp G'_z(λ, ζ)`, `|υ| = 1`, with `λ = l'_b(q)` (`exists_discForm`).
For all `λ = (λ_b)` near the values at the centres, and all `x` near the centre of `X`, the building `Ψ(x)` has an exact decomposition of the length `L₁` with the coordinates `υ e^σ ζ exp G'_z(λ_b, ζ)`. The equation `l'_b(q̂_b) = λ_b` for its pieces has at most one solution `λ`,
which depends only on `x`, and not on `L₁`.

* `CenterFam.readDiscs_unique`, `exists_discField`: a field of discs with given coordinates at one building.
* **`exists_comparison`**: these decompositions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The coordinates in `readDiscs` are the same near the point. -/
theorem CenterFam.readDiscs_unique {A : CenterFam δ} {Λ : Type} {G : (NodedSurface.sigma A.Y).S → Λ × ℂ → ℂ} {lam : Λ} {p : A.Sp 0} {z : (NodedSurface.sigma A.Y).S} (hz : z ∈ A.B.neg ∪ A.B.pos)
    {h h' : CoordAt (A.surf p) (A.pr p z)} (hh : h ∈ A.readDiscs G lam p (A.pr p z)) (hh' : h' ∈ A.readDiscs G lam p (A.pr p z)) : DiscAt.mk h = DiscAt.mk h' := by
  refine DiscAt.mk_eq.2 ⟨1, one_ne_zero, CenterFam.eventually_pr (P := fun x => h.1 x = 1 * h'.1 x) hz ?_⟩
  filter_upwards [hh z hz rfl, hh' z hz rfl] with y a b
  rw [a, b, one_mul]

/-- **A field of discs with given coordinates** at one member of a family. -/
theorem CenterFam.exists_discField (A : CenterFam δ) {Λ : Type} (G : (NodedSurface.sigma A.Y).S → Λ × ℂ → ℂ) (lam : Λ) {p : A.Sp 0} (hp : p ∈ A.O) :
    ∃ d : DiscFam δ, ∀ z ∈ A.B.neg ∪ A.B.pos, ∀ h ∈ A.readDiscs G lam p (A.pr p z), d (A.glued p hp) (A.pr p z) = DiscAt.mk h := by
  classical
  let v : ∀ x : (A.glued p hp).dom.S, DiscAt (A.glued p hp).dom x := fun x => if H : (A.readDiscs G lam p x).Nonempty then DiscAt.mk H.some else Classical.arbitrary _
  refine ⟨update (fun β x => Classical.arbitrary _) (A.glued p hp) v, fun z hz h hh => ?_⟩
  rw [update_self]
  have H : (A.readDiscs G lam p (A.pr p z)).Nonempty := ⟨h, hh⟩
  exact (dif_pos H).trans (CenterFam.readDiscs_unique hz H.some_mem hh)

set_option maxHeartbeats 1600000 in
/-- **Decompositions with prescribed parameters.**  Let `L₁` be large. For `(λ, x)` near `(λ₀, centre)` the building `Ψ(x)` has an exact decomposition of the length `L₁` with the coordinates `υ e^σ ζ exp G'_z(λ_b, ζ)` at the ends of the pieces;
it is near the inclusions of the pieces, its pieces are isomorphic to members `q̂_b` of `X_b` near the centres, and if `l'_b(q̂_b) = λ_b` for all `b`, then `λ = μ(x)` with a function `μ` which does not depend on `L₁`. -/
theorem exists_comparison [CompactSpace Q] (ρ : EndStraightening H) (X : ChartData δ) {K : Type} [Fintype K] (A : K → CenterFam δ) (Xb : K → ChartData δ)
    (Φ : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem))
    {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (hRo : ∀ b (V : Set (NodedSurface.sigma X.Y).S), IsOpen V → IsOpen {y | ∀ s, R b y s → s ∈ V})
    {R' : ∀ b, (NodedSurface.sigma (Xb b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (hR : ∀ b y₀ y s, (Φ b).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → R b y₀ s → R' b y s) (hM : HasPieceMaps ρ X A R)
    {m : K → ℕ} {K' : ∀ b, Set (NodedSurface.sigma (Xb b).Y).S} {𝒰' : ∀ b, Set (ParOf (Xb b) × CoreMap (Xb b))} {l' : ∀ b, ParOf (Xb b) → CoreMap (Xb b) → Fin (m b) → ℝ} {G' : ∀ b, (NodedSurface.sigma (Xb b).Y).S → (Fin (m b) → ℝ) × ℂ → ℂ}
    (hK' : ∀ b, Core (Xb b) (K' b)) (hv' : ∀ b, Visible (Xb b) (K' b) (Xb b).center) (hl' : ∀ b, LevelSmoothOn (K' b) (𝒰' b) (l' b)) (hm' : ∀ b, ((Xb b).𝓕.famPar (Xb b).center, uOf (Xb b).center) ∈ 𝒰' b)
    (hG' : ∀ b, ∀ z ∈ (Xb b).B.neg ∪ (Xb b).B.pos, IsHolFam (G' b z) (l' b ((Xb b).𝓕.famPar (Xb b).center) (uOf (Xb b).center))) (hG0 : ∀ b z l, G' b z (l, 0) = 0) :
    ∀ᶠ σ : ℝ in atTop, ∃ μ : X.Sp 0 → ∀ b, Fin (m b) → ℝ, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) →
      ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (Xb b).Y) (NodedSurface.sigma X.Y) (fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) R', ∀ᶠ L₁ in atTop,
        ∀ᶠ y : (∀ b, Fin (m b) → ℝ) × X.Sp 0 in 𝓝 (fun b => l' b ((Xb b).𝓕.famPar (Xb b).center) (uOf (Xb b).center), X.center), ∀ hx : y.2 ∈ X.O,
          ∃ (d : K → DiscFam δ) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : K → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition ρ L₁ d β (X.glued y.2 hx)),
            (∀ b, q b ∈ U b) ∧ D.IsExact (fun b => pullDiscs (Ψ b) (formDiscs (Xb b) (G' b) (y.1 b) σ (q b) (hq b))) ∧
            (∀ b i, ∀ w ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) w)⟩ = X.pr y.2 s) ∧
            ((∀ b, l' b ((Xb b).𝓕.famPar (q b)) (uOf (q b)) = y.1 b) → y.1 = μ y.2) := by
  let C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem (Φ b) := fun b => (FamChange.nonempty _ (Φ b)).some
  choose m₂ K₁ 𝒰 F₁ F₂ G a1 a2 a3 a4 a5 a6 a7 using fun b => (C b).exists_pairForm (hK' b) (hv' b) (hl' b) (hm' b) (hG' b) (hG0 b)
  let τ₀ : ∀ b, (Fin (m b) → ℝ) × (Fin (m₂ b) → ℝ) := fun b => (l' b ((Xb b).𝓕.famPar (Xb b).center) (uOf (Xb b).center), F₂ b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center))
  let G₁ : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, (Fin (m b) → ℝ) × (Fin (m₂ b) → ℝ)) × ℂ → ℂ := fun b z q => G b z (q.1 b, q.2)
  have hG₁ : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G₁ b z) τ₀ := fun b z hz =>
    (a6 b z hz).comp_par (π := fun w : ∀ b, (Fin (m b) → ℝ) × (Fin (m₂ b) → ℝ) => w b) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) b).contDiffAt)
  filter_upwards [hM _ G₁ τ₀ hG₁] with σ hσ
  obtain ⟨M⟩ := hσ
  obtain ⟨_, _, lam, Cτ, -, -, -, -, b4, b5⟩ := M.exists_solution a1 (l := fun b o u => (F₁ b o u, F₂ b o u)) (fun b => (a2 b).prodMk (a3 b)) a4 fun b => Prod.ext (a5 b) rfl
  obtain ⟨v, v1, v2⟩ := M.exists_partialSolution a1 a3 a4 fun _ => rfl
  let l₀ : ∀ b, Fin (m b) → ℝ := fun b => l' b ((Xb b).𝓕.famPar (Xb b).center) (uOf (Xb b).center)
  let T : (∀ b, Fin (m b) → ℝ) × X.Sp 0 → (∀ b, (Fin (m b) → ℝ) × (Fin (m₂ b) → ℝ)) := fun y b => (y.1 b, v y b)
  have hT : Tendsto T (𝓝 (l₀, X.center)) (𝓝 τ₀) := tendsto_pi_nhds.2 fun b => ((continuous_apply b).comp continuous_fst |>.tendsto (l₀, X.center)).prodMk_nhds ((continuous_apply b).tendsto _ |>.comp v1)
  have hT' : Tendsto (fun y => (T y, y.2)) (𝓝 (l₀, X.center)) (𝓝 (τ₀, X.center)) := hT.prodMk_nhds (continuous_snd.tendsto _)
  -- the transitions at the pieces
  have t1 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ∀ hx : x ∈ (A b).O, ∃ (hq : (C b).f x ∈ (Xb b).O) (Ψ : Building.Iso ((A b).glued x hx) ((Xb b).glued ((C b).f x) hq)), (C b).Over hx hq Ψ := fun b =>
    (C b).eventually_iso.mono fun x h hx => (h hx).2.2
  refine ⟨fun x b => (lam (X.𝓕.famPar x) (uOf x) b).1, fun U hU 𝒩 => ?_⟩
  have t3 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → (C b).f x ∈ U b := fun b => eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually (hU b))
  obtain ⟨𝒩', t4⟩ := FamChange.exists_pullTest C hRo hR 𝒩
  filter_upwards [b5, v2, M.decomposition 𝒩', eventually_all.2 fun b => M.near b _ ((t1 b).and ((t3 b).and ((a7 b).and (t4 b))))] with L c1 c2 c3 c4
  filter_upwards [(continuous_snd.tendsto (l₀, X.center)).eventually c1, c2, hT'.eventually c3, hT'.eventually (eventually_all.2 c4), hT.eventually b4] with y e1 e2 e3 e4 e5 hx
  obtain ⟨hQ, e3⟩ := e3 hx
  have e2 : ∀ b, F₂ b ((A b).𝓕.famPar (M.Q L b (T y, y.2))) ((A b).uOf (M.Q L b (T y, y.2))) = v y b := e2 hx
  choose hq Ψ hΨ using fun b => (e4 b).1 (hQ b)
  choose d hd using fun b => (A b).exists_discField (fun z q => G₁ b z q + σ) (T y) (hQ b)
  obtain ⟨D, hD, hD'⟩ := e3 d hd
  have e6 := fun b => (e4 b).2.2.1 (hQ b) (hq b) (Ψ b) (hΨ b)
  refine ⟨d, _, hq, _, Ψ, D, fun b => (e4 b).2.1 (hQ b), hD.mono fun b x hx => ?_, fun b i w hw => ?_, fun h => ?_⟩
  · rw [CenterFam.free_glued] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have := (e6 b).2 (y.1 b) σ z hz
    rw [e2 b] at this
    exact this
  · obtain ⟨j, y₁, f1, f2, f5⟩ := (e4 b).2.2.2 (hQ b) (hq b) (Ψ b) (hΨ b) i w hw
    obtain ⟨s, f3, f4⟩ := hD' b j y₁ f1
    exact ⟨s, f5 f3, (congrArg (fun z => D.Θ ⟨b, z⟩) f2).trans f4⟩
  · have h1 := (e1 hx).2 (T y) e5 fun b => Prod.ext ((e6 b).1.trans (h b)) (e2 b)
    exact funext fun b => congrArg Prod.fst (congrFun h1 b)

end SFT.Perturbation
