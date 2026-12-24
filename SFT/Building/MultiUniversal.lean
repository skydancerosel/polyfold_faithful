import SFT.Building.MultiFamily

/-!
# The universal property for disconnected noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Section 17.

Let `T` be a `FamilySystem` of `(α c)_c`, and let `β_t` be the disjoint union of the surfaces `β_{t_c}`, `t_c = (b_c, k_c, σ_c)`, of finitely many noded surfaces `S'_c` with
gluing parameters `b_c`, complex structures `k_c` and moving points `σ_c`.

* **`FamilySystem.exists_germ`**: an isomorphism `ψ : β_{t₀} → α_{o₀}` extends to a germ of isomorphisms `φ_t : β_t → α_{M(t)}`. It preserves the pieces: for the
  bijection `e` of the pieces given by `ψ`, the parameter `M(t)_{e(c)}` and the map on the piece `c` depend on `t_c` only, and they are germs as in Theorem 2.19 of the memoir.
* **`FamilySystem.exists_total_germ`**: the same as a germ of isomorphisms of the disjoint unions, with `M(t₀) = o₀` and `φ_{t₀} = ψ`.
* **`FamilySystem.germ_unique`**: the germ is determined by its value at `t₀`.
* **`IsSmoothGermAt.smoothIsoAt`**: along smooth finite-dimensional families of parameters the germs and their inverses are smooth families of isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type}

/-! ## 1. One piece -/

section OnePiece

variable {α : MarkedSurface L} {F : LocalFamily α} {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {J : Type} {ℓ : J → L}

instance nonempty_glued {X : NodalSurface 0} (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) : Nonempty (𝒟.Glued c) := by
  obtain ⟨x⟩ := nonempty_piece (𝒟.glueC c X.j fun _ _ _ => rfl)
  exact ⟨x⟩

/-- The inverse of a family of maps. -/
def invFam {T : Type*} {A B : T → Type*} [∀ t, Nonempty (A t)] (f : ∀ t, A t → B t) (t : T) : B t → A t := invFun (f t)

/-- **Along a smooth family of parameters, a germ of the universal property is a smooth family of isomorphisms**, together with the inverses. -/
theorem IsSmoothGermAt.smoothIsoAt {μ : DomainPar 𝒟' J → F.O}
    {f : ∀ t : DomainPar 𝒟' J, 𝒟'.Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))} {t₀ : DomainPar 𝒟' J}
    (h : ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt .exponential ℓ F μ f t) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {τ : W → DomainPar 𝒟' J} {w₀ : W} (h0 : τ w₀ = t₀) (hτ : ∀ᶠ w in 𝓝 w₀, SmoothInto τ w) :
    SmoothIsoAt 𝒟' F.𝒟 id (fun w => (τ w).1) (fun w => F.a (μ (τ w))) (fun w => f (τ w)) (invFam fun w => f (τ w)) w₀ := by
  have h1 : ∀ᶠ w in 𝓝 w₀, IsSmoothGermAt .exponential ℓ F μ f (τ w) := hτ.self_of_nhds.continuousAt.eventually (h0 ▸ h)
  have h2 : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => (μ (τ w)).1) w ∧ CoreSmoothAt 𝒟' F.𝒟 id (fun w => GluingProfile.exponential.par (τ w).1)
      (fun w => F.c .exponential (μ (τ w))) (fun w => f (τ w)) w := by
    filter_upwards [h1, hτ] with w a1 a2 using a1.smooth W τ w rfl a2
  refine smoothIsoAt_of_core ⟨fun w => (τ w).1.1, hτ.mono fun w a => a.par, Eventually.of_forall fun _ => rfl⟩
    ⟨fun w => (μ (τ w)).1.1, h2.mono fun w a => contDiffAt_fst.comp w a.1, Eventually.of_forall fun _ => rfl⟩ (h2.mono fun w a => a.2) ?_ ?_
  · filter_upwards [h1] with w a
    obtain ⟨φ, hφ⟩ := a.iso
    exact ⟨_, _, _, _, φ.1, hφ⟩
  · filter_upwards [h1] with w a ζ
    obtain ⟨φ, hφ⟩ := a.iso
    refine leftInverse_invFun (f := f (τ w)) (fun x y hxy => φ.φ.injective ?_) ζ
    exact (hφ x).trans (hxy.trans (hφ y).symm)

/-- **The germ is determined by its value at `t₀`.** -/
theorem IsSmoothGermAt.unique (hF : IsUniformizing .exponential F) {μ μ' : DomainPar 𝒟' J → F.O}
    {f : ∀ t : DomainPar 𝒟' J, 𝒟'.Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))}
    {f' : ∀ t : DomainPar 𝒟' J, 𝒟'.Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ' t))} {t₀ : DomainPar 𝒟' J}
    (h : ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt .exponential ℓ F μ f t) (h' : ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt .exponential ℓ F μ' f' t)
    (h0 : ∀ ζ, ∀ q ∈ F.𝒟.dom (F.c .exponential (μ t₀)), f t₀ ζ = F.𝒟.proj (F.c .exponential (μ t₀)) q →
      f' t₀ ζ = F.𝒟.proj (F.c .exponential (μ' t₀)) q) :
    ∀ᶠ t in 𝓝 t₀, μ' t = μ t ∧ ∀ ζ, ∀ q ∈ F.𝒟.dom (F.c .exponential (μ t)),
      f t ζ = F.𝒟.proj (F.c .exponential (μ t)) q → f' t ζ = F.𝒟.proj (F.c .exponential (μ' t)) q := by
  refine hF.germ_unique h.self_of_nhds.continuousAt h'.self_of_nhds.continuousAt h.self_of_nhds.coreContinuousAt h'.self_of_nhds.coreContinuousAt ?_ fun p hp => ?_
  · filter_upwards [h, h'] with t a a'
    obtain ⟨φ, hφ⟩ := a.iso
    obtain ⟨φ', hφ'⟩ := a'.iso
    refine ⟨φ.symm.trans φ', fun ζ => (congrArg φ'.φ ?_).trans (hφ' ζ)⟩
    exact (congrArg φ.symm.φ (hφ ζ).symm).trans (φ.symm_apply_apply ζ)
  · obtain ⟨φ, hφ⟩ := h.self_of_nhds.iso
    have hpd : p ∈ F.𝒟.dom (F.c .exponential (μ t₀)) := mem_dom_of_not_mem fun x hx => hp (SmallDiskStructure.mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
    obtain ⟨p', a1, a2, a3⟩ := exists_lift_of_iso (F' := F) φ.1 (fun hn => hp (SmallDiskStructure.mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩)) hpd
    have a4 := (hφ _).symm.trans a3
    exact ⟨p', a1, a2, a4, h0 _ p hpd a4⟩

/-- Members with equal parameters. -/
def surfCast {o o' : F.O} (h : o = o') : MarkedSurface.Iso (F.surf .exponential o) (F.surf .exponential o') := h ▸ MarkedSurface.Iso.refl _

theorem surfCast_proj {o o' : F.O} (h : o = o') (p : α.X.S) :
    (surfCast h).φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o') p := by subst h; rfl

end OnePiece

/-! ## 2. The germ -/

variable {I : Type} [Finite I] {α : I → MarkedSurface L} {S : GluingSystem α}

namespace FamilySystem

open ParamSystem

variable (T : FamilySystem S) {I' : Type} [Finite I'] {X' : I' → NodalSurface 0} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {J : I' → Type} [∀ c, Finite (J c)]
  {ℓ : ∀ c, J c → L}

/-- **A germ of isomorphisms** `φ_t : β_t → α_{M(t)}` near `t₀` which on the piece `c` depends on `t_c` only, and there is a germ as in Theorem 2.19 of the memoir. `e` is the
bijection of the pieces. -/
structure Germ (T : FamilySystem S) (ℓ : ∀ c, J c → L) (t₀ : ∀ c, DomainPar (𝒟' c) (J c)) where
  /-- the bijection of the pieces -/
  e : I' ≃ I
  /-- the parameter -/
  μ : ∀ c, DomainPar (𝒟' c) (J c) → (T.F (e c)).O
  /-- the map -/
  φ : ∀ c, ∀ t : DomainPar (𝒟' c) (J c), (𝒟' c).Glued (GluingProfile.exponential.par t.1) → (T.F (e c)).𝒟.Glued ((T.F (e c)).c .exponential (μ c t))
  smooth : ∀ c, ∀ᶠ t in 𝓝 (t₀ c), IsSmoothGermAt .exponential (ℓ c) (T.F (e c)) (μ c) (φ c) t

/-- **The universal property**: an isomorphism `ψ : β_{t₀} → α_{o₀}` extends to a germ of isomorphisms. -/
theorem exists_germ {t₀ : ∀ c, DomainPar (𝒟' c) (J c)} (ht : ∀ c, GoodPoints .exponential (t₀ c)) (o₀ : T.Par)
    (ψ : MultiIso (fun c => domSurf .exponential (ℓ c) (t₀ c)) (T.member o₀)) :
    ∃ g : Germ T ℓ t₀, (∀ c, g.μ c (t₀ c) = o₀ (g.e c)) ∧ ∀ c ζ, ∀ q ∈ (S.G (g.e c)).𝒟.dom (T.plumb o₀ (g.e c)),
      ψ.1.φ ⟨c, ζ⟩ = T.pr o₀ (g.e c) q → g.φ c (t₀ c) ζ = (S.G (g.e c)).𝒟.proj ((T.F (g.e c)).c .exponential (g.μ c (t₀ c))) q := by
  choose μ φ h1 h2 h3 using fun c => T.universal (ψ.perm c) (X' c) (𝒟' c) (J c) (ℓ c) (t₀ c) (ht c) (o₀ (ψ.perm c)) (ψ.piece c)
  refine ⟨⟨ψ.perm, μ, φ, h3⟩, h1, fun c ζ q hq h => h2 c ζ q hq ?_⟩
  exact sigma_mk_injective (β := fun c => (T.member o₀ c).X.S) ((ψ.app_eq c ζ).symm.trans h)

namespace Germ

variable {T} {t₀ : ∀ c, DomainPar (𝒟' c) (J c)} (g : Germ T ℓ t₀)

/-- The parameter `M(t)`, with `M(t)_{e(c)} = μ_c(t_c)`. -/
def total (t : ∀ c, DomainPar (𝒟' c) (J c)) : T.Par := Equiv.piCongrLeft (fun c => (T.F c).O) g.e fun c => g.μ c (t c)

theorem total_apply (t : ∀ c, DomainPar (𝒟' c) (J c)) (c : I') : g.total t (g.e c) = g.μ c (t c) := Equiv.piCongrLeft_apply_apply _ _ _ _

theorem continuousAt_total : ContinuousAt g.total t₀ := continuousAt_pi.2 fun c' => by
  obtain ⟨c, rfl⟩ := g.e.surjective c'
  have h1 : (fun t => g.total t (g.e c)) = fun t : (∀ c, DomainPar (𝒟' c) (J c)) => g.μ c (t c) := funext fun t => g.total_apply t c
  rw [h1]
  exact ContinuousAt.comp (g := g.μ c) (g.smooth c).self_of_nhds.continuousAt (continuous_apply c).continuousAt

/-- **The isomorphisms of the disjoint unions.** -/
theorem eventually_iso : ∀ᶠ t in 𝓝 t₀, ∃ Φ : MultiIso (fun c => domSurf .exponential (ℓ c) (t c)) (T.member (g.total t)), ∀ c ζ,
    ∀ q ∈ (S.G (g.e c)).𝒟.dom ((T.F (g.e c)).c .exponential (g.μ c (t c))),
      g.φ c (t c) ζ = (S.G (g.e c)).𝒟.proj ((T.F (g.e c)).c .exponential (g.μ c (t c))) q → Φ.1.φ ⟨c, ζ⟩ = T.pr (g.total t) (g.e c) q := by
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ c, IsSmoothGermAt .exponential (ℓ c) (T.F (g.e c)) (g.μ c) (g.φ c) (t c) :=
    eventually_all.2 fun c => (continuous_apply c).continuousAt.eventually (g.smooth c)
  filter_upwards [h1] with t ht
  choose χ hχ using fun c => (ht c).iso
  refine ⟨.ofPieces g.e fun c => (χ c).trans (surfCast (F := T.F (g.e c)) (g.total_apply t c).symm), fun c ζ q _ h => congrArg (Sigma.mk (g.e c)) ?_⟩
  refine (congrArg (surfCast (F := T.F (g.e c)) (g.total_apply t c).symm).φ ((hχ c ζ).trans h)).trans ?_
  exact surfCast_proj (F := T.F (g.e c)) (g.total_apply t c).symm q

end Germ

/-- **The universal property for the disjoint unions**: an isomorphism `ψ : β_{t₀} → α_{o₀}` extends to a germ of isomorphisms `Φ_t : β_t → α_{M(t)}`, with `M(t₀) = o₀`, `Φ_{t₀} = ψ`. -/
theorem exists_total_germ {t₀ : ∀ c, DomainPar (𝒟' c) (J c)} (ht : ∀ c, GoodPoints .exponential (t₀ c)) (o₀ : T.Par)
    (ψ : MultiIso (fun c => domSurf .exponential (ℓ c) (t₀ c)) (T.member o₀)) :
    ∃ g : Germ T ℓ t₀, g.total t₀ = o₀ ∧ ContinuousAt g.total t₀ ∧
      (∀ᶠ t in 𝓝 t₀, ∃ Φ : MultiIso (fun c => domSurf .exponential (ℓ c) (t c)) (T.member (g.total t)), ∀ c ζ,
        ∀ q ∈ (S.G (g.e c)).𝒟.dom ((T.F (g.e c)).c .exponential (g.μ c (t c))),
          g.φ c (t c) ζ = (S.G (g.e c)).𝒟.proj ((T.F (g.e c)).c .exponential (g.μ c (t c))) q → Φ.1.φ ⟨c, ζ⟩ = T.pr (g.total t) (g.e c) q) ∧
      ∀ c ζ, ∀ q ∈ (S.G (g.e c)).𝒟.dom (T.plumb o₀ (g.e c)), ψ.1.φ ⟨c, ζ⟩ = T.pr o₀ (g.e c) q →
        g.φ c (t₀ c) ζ = (S.G (g.e c)).𝒟.proj ((T.F (g.e c)).c .exponential (g.μ c (t₀ c))) q := by
  obtain ⟨g, h1, h2⟩ := T.exists_germ ht o₀ ψ
  refine ⟨g, funext fun c' => ?_, g.continuousAt_total, g.eventually_iso, h2⟩
  obtain ⟨c, rfl⟩ := g.e.surjective c'
  exact (g.total_apply t₀ c).trans (h1 c)

/-- **Uniqueness**: two germs with the same bijection of the pieces which agree at `t₀` agree near `t₀`. -/
theorem germ_unique {t₀ : ∀ c, DomainPar (𝒟' c) (J c)} {e : I' ≃ I} {μ μ' : ∀ c, DomainPar (𝒟' c) (J c) → (T.F (e c)).O}
    {φ : ∀ c, ∀ t : DomainPar (𝒟' c) (J c), (𝒟' c).Glued (GluingProfile.exponential.par t.1) → (T.F (e c)).𝒟.Glued ((T.F (e c)).c .exponential (μ c t))}
    {φ' : ∀ c, ∀ t : DomainPar (𝒟' c) (J c), (𝒟' c).Glued (GluingProfile.exponential.par t.1) → (T.F (e c)).𝒟.Glued ((T.F (e c)).c .exponential (μ' c t))}
    (h : ∀ c, ∀ᶠ t in 𝓝 (t₀ c), IsSmoothGermAt .exponential (ℓ c) (T.F (e c)) (μ c) (φ c) t)
    (h' : ∀ c, ∀ᶠ t in 𝓝 (t₀ c), IsSmoothGermAt .exponential (ℓ c) (T.F (e c)) (μ' c) (φ' c) t)
    (h0 : ∀ c ζ, ∀ q ∈ (T.F (e c)).𝒟.dom ((T.F (e c)).c .exponential (μ c (t₀ c))),
      φ c (t₀ c) ζ = (T.F (e c)).𝒟.proj ((T.F (e c)).c .exponential (μ c (t₀ c))) q →
        φ' c (t₀ c) ζ = (T.F (e c)).𝒟.proj ((T.F (e c)).c .exponential (μ' c (t₀ c))) q) :
    ∀ᶠ t : ∀ c, DomainPar (𝒟' c) (J c) in 𝓝 t₀, ∀ c : I', μ' c (t c) = μ c (t c) ∧ ∀ ζ : (𝒟' c).Glued (GluingProfile.exponential.par (t c).1), ∀ q ∈ (T.F (e c)).𝒟.dom ((T.F (e c)).c .exponential (μ c (t c))),
      φ c (t c) ζ = (T.F (e c)).𝒟.proj ((T.F (e c)).c .exponential (μ c (t c))) q →
        φ' c (t c) ζ = (T.F (e c)).𝒟.proj ((T.F (e c)).c .exponential (μ' c (t c))) q := by
  have h1 := fun c => IsSmoothGermAt.unique (F := T.F (e c)) (𝒟' := 𝒟' c) (ℓ := ℓ c) (μ := μ c) (μ' := μ' c) (f := φ c) (f' := φ' c) (t₀ := t₀ c)
    (T.isUniformizing (e c)) (h c) (h' c) (h0 c)
  have h2 := fun c => ((continuous_apply c).continuousAt (x := t₀)).eventually (h1 c)
  have h3 := eventually_all.2 h2
  exact h3

end FamilySystem

end SFT
