import SFT.Building.BundleTransitionFrame
import SFT.Building.CoreSmoothUnique

/-!
# The transitions between the strong bundles over two charts are local strong bundle isomorphisms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6,
Proposition 3.39; blueprint for the stable buildings, 14.5.

Let `Φ(x) = (x, Φ_x, f(x))`, `x ∈ S`, be a core-smooth germ of transitions between two charts, for which `f` is an sc-diffeomorphism onto an open set.

* **`FormData.HasFibreMaps.exists_near`**: the operators of `HasFibreMaps` for such a germ.
* `FormData.Represents.inverse`: operators which represent `Φ` and `Φ⁻¹` are inverse to each other on the fibres.
* **`FormData.exists_mbLocIso`**: if `HasFibreMaps` holds in both directions, then near every point of `S` the map `(p, ξ) ↦ (f(p), A(p) ξ)` is a local strong bundle isomorphism `K → K'` over `f`, and
  in the fibres it is `e ↦ e ∘ TΦ_p⁻¹`.

These are intermediate steps: `HasFibreMaps` is a hypothesis here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GroupoidStr (TransitionSet)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

/-! ## 1. Transitions with given ends -/

namespace FormData

variable {D : X.FormData} {D' : X'.FormData}

/-- The isomorphism of a transition with given ends `p`, `p'`. -/
theorem exists_isoTo (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) {p : X.Sp 0} (hp : p ∈ X.O) {p' : X'.Sp 0} (hp' : p' ∈ X'.O) (hs : (trSrc b).down.1 = p) (ht : (trTgt b).down.1 = p') :
    ∃ F : Building.Iso (glued p hp) (glued p' hp'), (∀ y y', (F.φ.φ (pr p y) = pr p' y') = trRel b y y') ∧
      ∀ A : X.Fm 0 →L[ℝ] X'.Fm 0, Represents D D' F A → Represents D D' (trIso b) A := by
  subst hs; subst ht
  exact ⟨trIso b, fun _ _ => rfl, fun _ h => h⟩

/-! ## 2. The operators for a germ -/

/-- The isomorphisms of a germ over `O ∩ N`, as in `HasFibreMaps`. -/
theorem exists_isoFamily {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {N : Set (X.Sp 0)} {f : X.Sp 0 → X'.Sp 0} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ : X.Sp 0 → P}
    (hs : ∀ x : X.Space, x.down.1 ∈ N → trSrc (Φ x) = x) (hf : ∀ x : X.Space, x.down.1 ∈ N → (trTgt (Φ x)).down.1 = f x.down.1)
    (h : ∀ x : X.Space, x.down.1 ∈ N → SmoothFamilyAt (fun x : X.Space => θ x.down.1) (fun x => (trSrc (Φ x)).down.1) (fun x => (trTgt (Φ x)).down.1) (fun x => trRel (Φ x)) x) :
    ∃ (hf' : ∀ p ∈ X.O ∩ N, f p ∈ X'.O) (F : ∀ p : ↥(X.O ∩ N), Building.Iso (glued p.1 p.2.1) (glued (f p.1) (hf' p.1 p.2))),
      (∀ p : ↥(X.O ∩ N), SmoothFamilyAt (fun p : ↥(X.O ∩ N) => θ p.1) (fun p => p.1) (fun p => f p.1) (fun p y y' => (F p).φ.φ (pr p.1 y) = pr (f p.1) y') p) ∧
      ∀ (p : ↥(X.O ∩ N)) (A : X.Fm 0 →L[ℝ] X'.Fm 0), Represents D D' (F p) A → Represents D D' (trIso (Φ (ULift.up ⟨p.1, p.2.1⟩ : X.Space))) A := by
  have hf' : ∀ p ∈ X.O ∩ N, f p ∈ X'.O := fun p hp => by
    rw [← hf (ULift.up ⟨p, hp.1⟩ : X.Space) hp.2]
    exact (trTgt (Φ (ULift.up ⟨p, hp.1⟩ : X.Space))).down.2
  have e1 : ∀ p : ↥(X.O ∩ N), (trSrc (Φ (ULift.up ⟨p.1, p.2.1⟩ : X.Space))).down.1 = p.1 := fun p => by
    rw [hs (ULift.up ⟨p.1, p.2.1⟩) p.2.2]
  choose F hF hR using fun p : ↥(X.O ∩ N) => exists_isoTo (D := D) (D' := D') (Φ (ULift.up ⟨p.1, p.2.1⟩ : X.Space)) p.2.1 (hf' p.1 p.2) (e1 p) (hf _ p.2.2)
  refine ⟨hf', F, fun p => ?_, hR⟩
  have hr : Continuous fun p : ↥(X.O ∩ N) => (ULift.up ⟨p.1, p.2.1⟩ : X.Space) := continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)
  have h1 := (h (ULift.up ⟨p.1, p.2.1⟩) p.2.2).comp_map (r := fun p : ↥(X.O ∩ N) => (ULift.up ⟨p.1, p.2.1⟩ : X.Space)) (t₁ := p) hr.continuousAt
  have k1 : (fun p : ↥(X.O ∩ N) => (trSrc (Φ (ULift.up ⟨p.1, p.2.1⟩ : X.Space))).down.1) = fun p => p.1 := funext e1
  have k2 : (fun p : ↥(X.O ∩ N) => (trTgt (Φ (ULift.up ⟨p.1, p.2.1⟩ : X.Space))).down.1) = fun p => f p.1 := funext fun p => hf _ p.2.2
  have k3 : (fun p : ↥(X.O ∩ N) => trRel (Φ (ULift.up ⟨p.1, p.2.1⟩ : X.Space))) = fun p y y' => (F p).φ.φ (pr p.1 y) = pr (f p.1) y' := funext fun p => funext fun y => funext fun y' => (hF p y y').symm
  rw [k1, k2, k3] at h1
  exact h1

/-- **The operators of `HasFibreMaps` near a point of a core-smooth germ.** -/
theorem HasFibreMaps.exists_near (H : HasFibreMaps D D') {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (c : IsSmoothGerm hX hX' Φ S) (hS : IsOpen S)
    (hs : ∀ x ∈ S, trSrc (Φ x) = x) {x₀ : X.Space} (hx₀ : x₀ ∈ S) :
    ∃ N : Set (X.Sp 0), IsOpen N ∧ x₀.down.1 ∈ N ∧ ∃ A : X.Sp 0 → X.Fm 0 →L[ℝ] X'.Fm 0, ScFibMap (E := X.Sp) (F := X.Fm) (F' := X'.Fm) (N ∩ X.quad) A ∧
      ∀ x : X.Space, x.down.1 ∈ N → x ∈ S ∧ Represents D D' (trIso (Φ x)) (A x.down.1) := by
  obtain ⟨N₁, hN₁, hxN₁, ⟨f, hf, hfe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := c x₀ hx₀
  obtain ⟨N₂, hN₂, rfl⟩ := X.isInducing_val.isOpen_iff.1 hS
  obtain ⟨N, hNe⟩ : ∃ N, N = N₁ ∩ N₂ := ⟨_, rfl⟩
  have hN : IsOpen N := hNe ▸ hN₁.inter hN₂
  have n1 : ∀ p ∈ N, p ∈ N₁ := fun p hp => (hNe ▸ hp : p ∈ N₁ ∩ N₂).1
  have n2 : ∀ p ∈ N, p ∈ N₂ := fun p hp => (hNe ▸ hp : p ∈ N₁ ∩ N₂).2
  have hx₀N : x₀.down.1 ∈ N := by rw [hNe]; exact ⟨hxN₁, hx₀⟩
  have hq : ∀ {M : Set (X.Sp 0)}, IsOpen M → IsRelOpenInQuadrant X.Sp X.quad (M ∩ X.quad) := fun {M} hM => ⟨X.retr.relOpen.isPartialQuadrant, M, hM, rfl⟩
  have hsub : N ∩ X.quad ⊆ N₁ ∩ X.quad := fun p hp => ⟨n1 p hp.1, hp.2⟩
  have gf : IsScSmooth (N ∩ X.quad) f := IsScSmooth.of_subset (hq hN).isScDomain hsub hf
  have gθ : IsScSmooth (F := ScBanach.const P) (N ∩ X.quad) θ := IsScSmooth.of_subset (hq hN).isScDomain hsub hθ
  obtain ⟨hf', F, hF, hR⟩ := exists_isoFamily (D := D) (D' := D') (Φ := Φ) (N := N) (f := f) (θ := θ) (fun x hx => hs x (n2 _ hx)) (fun x hx => hfe x (n2 _ hx) (n1 _ hx)) (fun x hx => hiso x (n2 _ hx) (n1 _ hx))
  obtain ⟨N', hN', hxN', A, hA, hAR⟩ := H N f P θ hN gf gθ hf' F hF x₀.down.1 ⟨x₀.down.2, hx₀N⟩
  refine ⟨N' ∩ N, hN'.inter hN, ⟨hxN', hx₀N⟩, A, hA.mono (hq hN') (hq (hN'.inter hN)) (fun p hp => ⟨hp.1.1, hp.2⟩), fun x hx => ⟨n2 _ hx.2, ?_⟩⟩
  exact hR ⟨x.down.1, x.down.2, hx.2⟩ _ (hAR ⟨x.down.1, x.down.2, hx.2⟩ hx.1)

/-- **Operators which represent a transition and its inverse are inverse to each other on the fibres.** -/
theorem Represents.inverse {b : (X.uniformizer hX).Trans (X'.uniformizer hX')} {A : X.Fm 0 →L[ℝ] X'.Fm 0} {B : X'.Fm 0 →L[ℝ] X.Fm 0} (hA : Represents D D' (trIso b) A)
    (hB : Represents D' D (trIso (hX := hX') (hX' := hX) b.inv) B) : ∀ ξ ∈ D.model.fib (trSrc b).down, B (A ξ) = ξ := by
  intro ξ hξ
  have hξ' : ξ ∈ X.Fm.levelSub (D.model.fib (trSrc b).down) 0 := by rw [ScBanach.levelSub_zero]; exact hξ
  have hB' : Represents D' D (trIso b).symm B := trIso_inv b ▸ hB
  obtain ⟨h1, h2⟩ := hA ⟨ξ, hξ'⟩
  obtain ⟨h3, h4⟩ := hB' ⟨_, h1⟩
  rw [h2, Building.Iso.act_symm, LinearEquiv.symm_apply_apply] at h4
  exact congrArg Subtype.val ((D.fibreEquiv₀ (trSrc b).down (m := 0) (Nat.zero_le 1)).injective h4)

/-! ## 3. The local strong bundle isomorphism -/

open scoped Classical in
/-- The map `(p, ξ) ↦ (f(p), A(p) ξ)`, where it is defined. -/
def fibRead (D : X.FormData) (D' : X'.FormData) (f : X.Space → X'.Space) (A : X.Sp 0 → X.Fm 0 →L[ℝ] X'.Fm 0) (k : D.Total) : D'.Total :=
  if h : ((f (D.proj k)).down.1, A k.down.1.1 k.down.1.2) ∈ D'.model.K then ULift.up ⟨_, h⟩ else ULift.up ⟨_, D'.model.zero_mem_K ⟨_, X'.center_mem⟩⟩

theorem fibRead_val {f : X.Space → X'.Space} {A : X.Sp 0 → X.Fm 0 →L[ℝ] X'.Fm 0} {k : D.Total} (h : A k.down.1.1 k.down.1.2 ∈ D'.model.fib (f (D.proj k)).down) :
    (fibRead D D' f A k).down.1 = ((f (D.proj k)).down.1, A k.down.1.1 k.down.1.2) := by
  have h1 : ((f (D.proj k)).down.1, A k.down.1.1 k.down.1.2) ∈ D'.model.K := (D'.model.mem_K_iff_fib (f (D.proj k)).down.2).2 h
  rw [fibRead, dif_pos h1]

theorem mem_fib_of_total (k : D.Total) : k.down.1.2 ∈ D.model.fib (D.proj k).down := (D.model.mem_K_iff_fib (D.proj k).down.2).1 k.down.2

/-- An operator which represents a transition maps the fibre to the fibre. -/
theorem Represents.mem_fib {b : (X.uniformizer hX).Trans (X'.uniformizer hX')} {A : X.Fm 0 →L[ℝ] X'.Fm 0} (hA : Represents D D' (trIso b) A) {ξ : X.Fm 0} (hξ : ξ ∈ D.model.fib (trSrc b).down) :
    A ξ ∈ D'.model.fib (trTgt b).down := by
  obtain ⟨h1, -⟩ := hA ⟨ξ, by rw [ScBanach.levelSub_zero]; exact hξ⟩
  rwa [ScBanach.levelSub_zero] at h1

/-- **The transitions of the bundle are local strong bundle isomorphisms.** Let `Φ` be a core-smooth germ of transitions on `S`, with an sc-diffeomorphism `f` onto an open set. Then near every point
of `S` there is a local strong bundle isomorphism `Θ : K → K'` over `f` with `Ψ̄'(Θ(p, ξ)) = Ψ̄(p, ξ) ∘ TΦ_p⁻¹`. -/
theorem exists_mbLocIso (H : HasFibreMaps D D') (H' : HasFibreMaps D' D) {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (c : IsSmoothGerm hX hX' Φ S) (hS : IsOpen S)
    (hs : ∀ x ∈ S, trSrc (Φ x) = x) {g : X'.Space → X.Space} (hd : X.polyfold.IsScDiffeoOn X'.polyfold (fun x => trTgt (Φ x)) g S ((fun x => trTgt (Φ x)) '' S)) {x₀ : X.Space} (hx₀ : x₀ ∈ S) :
    ∃ (V : Set X.Space) (V' : Set X'.Space) (Θ : D.Total → D'.Total), V ⊆ S ∧ x₀ ∈ V ∧ MBLocIso D.bundle D'.bundle (fun x => trTgt (Φ x)) Θ V V' ∧
      ∀ x ∈ V, ∀ (k : D.Total) (hk : D.proj k = trSrc (Φ x)), ∃ hk' : D'.proj (Θ k) = trTgt (Φ x), D'.toForms (trTgt (Φ x)) ⟨Θ k, hk'⟩ = (trIso (Φ x)).act 0 (D.toForms (trSrc (Φ x)) ⟨k, hk⟩) := by
  set f : X.Space → X'.Space := fun x => trTgt (Φ x) with hfdef
  have c' := c.inv hs hd
  have hS' : IsOpen (f '' S) := hd.isOpen_target
  have hgs : ∀ y ∈ f '' S, trSrc (hX := hX') (hX' := hX) (Φ (g y)).inv = y := fun y hy => hd.right_inv y hy
  obtain ⟨N, hN, hxN, A, hA, hAR⟩ := H.exists_near c hS hs hx₀
  obtain ⟨N', hN', hxN', B, hB, hBR⟩ := H'.exists_near c' hS' hgs (mem_image_of_mem f hx₀)
  let U : Set X.Space := {x | x.down.1 ∈ N}
  have hU : IsOpen U := hN.preimage X.isInducing_val.continuous
  let U' : Set X'.Space := {x | x.down.1 ∈ N'}
  have hU' : IsOpen U' := hN'.preimage X'.isInducing_val.continuous
  have hUS : U ⊆ S := fun x hx => (hAR x hx).1
  let V : Set X.Space := U ∩ f ⁻¹' U'
  have hV : IsOpen V := (hd.isScSmoothOn.continuousOn.mono hUS).isOpen_inter_preimage hU hU'
  have hVS : V ⊆ S := fun x hx => hUS hx.1
  have hdV := hd.restrict hV hVS
  -- the relations of the operators
  have rA : ∀ x ∈ V, ∀ ξ ∈ D.model.fib x.down, A x.down.1 ξ ∈ D'.model.fib (f x).down := fun x hx ξ hξ => by
    refine (hAR x hx.1).2.mem_fib ?_
    rw [hs x (hVS hx)]; exact hξ
  have key : ∀ y ∈ f '' S ∩ g ⁻¹' V, y.down.1 ∈ N' := fun y hy => by
    have h1 : f (g y) = y := hd.right_inv y hy.1
    have h2 : f (g y) ∈ U' := hy.2.2
    rw [h1] at h2; exact h2
  have rB : ∀ y ∈ f '' S ∩ g ⁻¹' V, ∀ ξ ∈ D'.model.fib y.down, B y.down.1 ξ ∈ D.model.fib (g y).down := fun y hy ξ hξ => by
    have h1 := (hBR y (key y hy)).2.mem_fib (ξ := ξ) (by
      rw [hgs y hy.1]; exact hξ)
    have h2 : trTgt (hX := hX') (hX' := hX) (Φ (g y)).inv = g y := hs _ (hVS hy.2)
    rw [h2] at h1; exact h1
  have hM : RetractBundle.IsFibRead D.model D'.model f A (fibRead D D' f A) V := fun k hk => fibRead_val (rA _ hk _ (mem_fib_of_total k))
  have hM' : RetractBundle.IsFibRead D'.model D.model g B (fibRead D' D g B) (f '' S ∩ g ⁻¹' V) := fun k hk => fibRead_val (rB _ hk _ (mem_fib_of_total k))
  refine ⟨V, _, fibRead D D' f A, hVS, ⟨hxN, hxN'⟩, RetractBundle.mbLocIso ⟨_, X.center_mem⟩ ⟨_, X'.center_mem⟩ hdV (G := N ∩ X.quad) (G' := N' ∩ X'.quad) ⟨X.retr.relOpen.isPartialQuadrant, N, hN, rfl⟩
    (fun x hx => ⟨hx.1, mem_quad x.down.2⟩) hA hM ⟨X'.retr.relOpen.isPartialQuadrant, N', hN', rfl⟩ (fun x hx => ⟨key x hx, mem_quad x.down.2⟩) hB hM' ?_ ?_, ?_⟩
  · intro x hx ξ hξ
    have h1 := (hBR (f x) hx.2).2
    have h2 : g (f x) = x := hd.left_inv x (hVS hx)
    have h3 : ∀ z, z = x → Represents D' D (trIso (hX := hX') (hX' := hX) (Φ z).inv) (B (f x).down.1) → Represents D' D (trIso (hX := hX') (hX' := hX) (Φ x).inv) (B (f x).down.1) := by rintro _ rfl h; exact h
    exact (hAR x hx.1).2.inverse (h3 _ h2 h1) ξ (by rw [hs x (hVS hx)]; exact hξ)
  · intro y hy ξ hξ
    have h1 := (hBR y (key y hy)).2
    have h2 := (hAR (g y) hy.2.1).2
    refine Represents.inverse (b := (Φ (g y)).inv) (hX := hX') (hX' := hX) h1 h2 ξ ?_
    rw [hgs y hy.1]; exact hξ
  · intro x hx k hk
    have hk1 : D.proj k = x := hk.trans (hs x (hVS hx))
    have hkV : D.proj k ∈ V := by rw [hk1]; exact hx
    have h1 : (fibRead D D' f A k).down.1 = _ := hM k hkV
    have hk' : D'.proj (fibRead D D' f A k) = trTgt (Φ x) := by
      refine ULift.ext _ _ (Subtype.ext ((congrArg Prod.fst h1).trans ?_))
      exact congrArg (fun x : X.Space => (f x).down.1) hk1
    refine ⟨hk', ?_⟩
    have hξ : k.down.1.2 ∈ X.Fm.levelSub (D.model.fib (trSrc (Φ x)).down) 0 := by rw [ScBanach.levelSub_zero, ← hk]; exact mem_fib_of_total k
    obtain ⟨h2, h3⟩ := (hAR x hx.1).2 ⟨_, hξ⟩
    refine Eq.trans ?_ (h3.trans ?_)
    · refine congrArg (D'.fibreEquiv₀ (trTgt (Φ x)).down (m := 0) (Nat.zero_le 1)) (Subtype.ext ?_)
      refine (congrArg Prod.snd h1).trans ?_
      have h4 : k.down.1.1 = x.down.1 := congrArg (fun x : X.Space => x.down.1) hk1
      exact congrArg (fun p => A p k.down.1.2) h4
    · rfl

end FormData

end ChartData

end SFT
