import Polyfold.Chapter6.TransportFunctor

/-!
# The limit of a continuous section along an open dense set

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6 (Theorem 6.6.17, the continuous sections of the orientation space); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

`L` is a transport along the sc-smooth paths of an M-polyfold `X`, with two elements in each fibre `O x`. Let `G ⊆ X` be open. A section which is continuous over `N ∩ G` need not have a limit at a point `x ∈ N`. It has one if the smooth points of `G` near `x` can be joined near `x` by sc-smooth paths in `G`.

* **`TraceJoined PX G x`**: the smooth points of `G` near `x` are joined near `x` by sc-smooth paths in `G`, and there are such points in each neighbourhood of `x`.
* `LocalTransport.IsLimitOn L G s N w`: `w` is a continuous section over `N` which agrees with `s` over `N ∩ G`.
* **`LocalTransport.exists_isLimitOn`**: the existence of `w`.
* **`LocalTransport.IsLimitOn.eq`**: two such sections have the same value at `x`.
* **`LocalTransport.IsLimitOn.eq_of_transport`**: the limit is found by the transport along one path to one point of `G`.
-/

set_option autoImplicit false

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace SFT

open Polyfold Polyfold.MPolyfold

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {O : ∀ x : X, x ∈ PX.smoothSet → Type v}

variable (PX) in
/-- **The smooth points of `G` near `x` are joined near `x` by sc-smooth paths in `G`**: each open `N ∋ x` contains an open `V ∋ x` such that `V ∩ G` has a smooth point and any two smooth points of `V ∩ G` are joined in `N ∩ G`. -/
def TraceJoined (G : Set X) (x : X) : Prop :=
  ∀ N : Set X, IsOpen N → x ∈ N → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ (∃ p ∈ V ∩ G, p ∈ PX.smoothSet) ∧
    ∀ p ∈ V ∩ G, ∀ q ∈ V ∩ G, p ∈ PX.smoothSet → q ∈ PX.smoothSet → PX.ScJoinedIn (N ∩ G) p q

/-- A smooth point of the open set `G` itself. -/
theorem traceJoined_of_mem {G : Set X} (hG : IsOpen G) {x : X} (hx : x ∈ G) (hs : x ∈ PX.smoothSet) : TraceJoined PX G x := fun N hN hxN => by
  obtain ⟨V, hV, hxV, hVN, h⟩ := PX.exists_nhds_scJoinedIn (hN.inter hG) ⟨hxN, hx⟩
  exact ⟨V, hV, hxV, fun y hy => (hVN hy).1, ⟨x, ⟨hxV, hx⟩, hs⟩, fun p hp q hq => h p hp.1 q hq.1⟩

namespace LocalTransport

open Polyfold.LocalTransport

variable (L : Polyfold.LocalTransport PX O) (G : Set X) (s : ∀ y (hy : y ∈ PX.smoothSet), O y hy)

/-- **`w` is a continuous section over `N` which agrees with `s` over `N ∩ G`.** -/
structure IsLimitOn (N : Set X) (w : ∀ y (hy : y ∈ PX.smoothSet), O y hy) : Prop where
  cont : L.IsContOn N w
  eq_on : ∀ y ∈ N ∩ G, ∀ hy : y ∈ PX.smoothSet, w y hy = s y hy

variable {L G s} {N N' : Set X} {w w' : ∀ y (hy : y ∈ PX.smoothSet), O y hy} {x : X}

theorem IsLimitOn.mono (h : IsLimitOn L G s N w) (hN' : IsOpen N') (hs : N' ⊆ N) : IsLimitOn L G s N' w :=
  ⟨h.cont.mono hN' hs, fun y hy => h.eq_on y ⟨hs hy.1, hy.2⟩⟩

/-- **The limit exists**: if `s` is continuous over `N₁ ∩ G`, there is a neighbourhood `N ⊆ N₁` of `x` and a continuous section over all of `N` which agrees with `s` over `N ∩ G`. -/
theorem exists_isLimitOn (htwo : ∀ y (hy : y ∈ PX.smoothSet), ∃ a b : O y hy, a ≠ b ∧ ∀ c, c = a ∨ c = b) (hG : TraceJoined PX G x) (hx : x ∈ PX.smoothSet) {N₁ : Set X} (hN₁ : IsOpen N₁) (hxN : x ∈ N₁)
    (hs : L.IsContOn (N₁ ∩ G) s) : ∃ N w, x ∈ N ∧ N ⊆ N₁ ∧ IsLimitOn L G s N w := by
  obtain ⟨a, -⟩ := htwo x hx
  obtain ⟨U, w₀, hw₀, -, hxU, -⟩ := Polyfold.LocalTransport.exists_isContOn L ⟨PX.smoothMk x hx, a⟩
  replace hxU : x ∈ U := hxU
  obtain ⟨V, hV, hxV, hVN, ⟨p, hp, hps⟩, hj⟩ := hG (N₁ ∩ U) (hN₁.inter hw₀.1) ⟨hxN, hxU⟩
  obtain ⟨w₁, hne, hoth⟩ := Polyfold.LocalTransport.exists_other htwo w₀
  have key : ∀ w : ∀ y (hy : y ∈ PX.smoothSet), O y hy, L.IsContOn U w → w p hps = s p hps → IsLimitOn L G s V w := fun w hw e =>
    ⟨hw.mono hV fun y hy => (hVN hy).2, fun y hy hys => by
      obtain ⟨γ, hγ, h₀, h₁, hγN⟩ := hj p hp y hy hps hys
      rw [← hw.2 γ hγ (fun t _ => (hγN _).1.2) h₀ h₁ hps hys, ← hs.2 γ hγ (fun t _ => ⟨(hγN _).1.1, (hγN _).2⟩) h₀ h₁ hps hys, e]⟩
  by_cases e : w₀ p hps = s p hps
  · exact ⟨V, w₀, hxV, fun y hy => (hVN hy).1, key w₀ hw₀ e⟩
  · exact ⟨V, w₁, hxV, fun y hy => (hVN hy).1, key w₁ (hw₀.of_other hne hoth) (hoth p hps _ (Ne.symm e)).symm⟩

/-- **The limit is unique**, also for two sections `s`, `s'` which agree on `G` near `x`. -/
theorem IsLimitOn.eq {s' : ∀ y (hy : y ∈ PX.smoothSet), O y hy} (h : IsLimitOn L G s N w) (h' : IsLimitOn L G s' N' w') (hG : TraceJoined PX G x) (hxN : x ∈ N) (hxN' : x ∈ N')
    (he : ∀ᶠ y in 𝓝 x, y ∈ G → ∀ hy : y ∈ PX.smoothSet, s y hy = s' y hy) (hx : x ∈ PX.smoothSet) : w x hx = w' x hx := by
  obtain ⟨A, hA, hAo, hxA⟩ := mem_nhds_iff.1 he
  obtain ⟨W, hW, hxW, hWN, hj⟩ := PX.exists_nhds_scJoinedIn (h.cont.1.inter h'.cont.1) ⟨hxN, hxN'⟩
  obtain ⟨V, -, -, hVW, ⟨p, hp, hps⟩, -⟩ := hG (W ∩ A) (hW.inter hAo) ⟨hxW, hxA⟩
  obtain ⟨γ, hγ, h₀, h₁, hγN⟩ := hj x hxW p (hVW hp.1).1 hx hps
  have hpN := hWN (hVW hp.1).1
  refine (L.transport γ hγ h₀ h₁ hx hps).injective ?_
  rw [h.cont.2 γ hγ (fun t _ => (hγN _).1) h₀ h₁ hx hps, h'.cont.2 γ hγ (fun t _ => (hγN _).2) h₀ h₁ hx hps, h.eq_on p ⟨hpN.1, hp.2⟩ hps, h'.eq_on p ⟨hpN.2, hp.2⟩ hps]
  exact hA (hVW hp.1).2 hp.2 hps

/-- **The limit from one point**: if the transport of `c` along one sc-smooth path in `N` from `x` to one point `p` of `G` is `s p`, then `c` is the limit at `x`. -/
theorem IsLimitOn.eq_of_transport (h : IsLimitOn L G s N w) {γ : (Fin 1 → ℝ) → X} (hγ : (rnPolyfold 1).IsScSmoothMap PX γ) (hγN : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ N) {p : X} (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p)
    (hx : x ∈ PX.smoothSet) (hps : p ∈ PX.smoothSet) (hp : p ∈ G) {c : O x hx} (hc : L.transport γ hγ h₀ h₁ hx hps c = s p hps) : c = w x hx := by
  refine (L.transport γ hγ h₀ h₁ hx hps).injective ?_
  rw [hc, h.cont.2 γ hγ hγN h₀ h₁ hx hps, h.eq_on p ⟨h₁ ▸ hγN 1 ⟨zero_le_one, le_rfl⟩, hp⟩ hps]

/-- The same with a continuous section in place of the path. -/
theorem IsLimitOn.eq_of_section (h : IsLimitOn L G s N w) {c : ∀ y (hy : y ∈ PX.smoothSet), O y hy} {N' : Set X} (hc : L.IsContOn N' c) (hxN : x ∈ N) (hxN' : x ∈ N') (hx : x ∈ PX.smoothSet)
    (he : ∃ᶠ p in 𝓝 x, p ∈ G ∧ ∃ hps : p ∈ PX.smoothSet, c p hps = s p hps) : c x hx = w x hx := by
  obtain ⟨W, hW, hxW, hWN, hj⟩ := PX.exists_nhds_scJoinedIn (h.cont.1.inter hc.1) ⟨hxN, hxN'⟩
  obtain ⟨p, ⟨hpG, hps, e⟩, hpW⟩ := (he.and_eventually (hW.mem_nhds hxW)).exists
  obtain ⟨γ, hγ, h₀, h₁, hγN⟩ := hj x hxW p hpW hx hps
  exact h.eq_of_transport hγ (fun t _ => (hγN _).1) h₀ h₁ hx hps hpG ((hc.2 γ hγ (fun t _ => (hγN _).2) h₀ h₁ hx hps).trans e)

end LocalTransport

end SFT
