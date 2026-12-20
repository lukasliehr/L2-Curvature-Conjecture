import Curvature.Geometry.OpenConnection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Koszul identity and uniqueness on every open set

A comparison rule can be arbitrary on smooth sections of its given open set.
The proof uses no local-coordinate formula for that rule. To separate vectors
even for indefinite metrics, test against a smooth section with an arbitrary
assigned value at the chosen point.
-/

open Filter Module Set IsManifold Bundle VectorField FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p : M} {U : Set M} {X Y Z : TangentField E M}
    {g : BilinearField 𝓘(ℝ, E) M}
    {D : TangentField E M → TangentField E M → TangentField E M}

local notation "I" => 𝓘(ℝ, E)

/-- `sc:geometry:koszul` for any compatible torsion-free connection on the open set. -/
theorem IsLeviCivitaOn.koszul (hD : IsLeviCivitaOn D g U) (hs : ∀ p u v, g p u v = g p v u)
    (hX : SmoothOn X U) (hY : SmoothOn Y U) (hZ : SmoothOn Z U) (hp : p ∈ U) :
    2 * g p (D X Y p) (Z p) =
      act X (fun q => g q (Y q) (Z q)) p +
      act Y (fun q => g q (X q) (Z q)) p -
      act Z (fun q => g q (X q) (Y q)) p +
      g p (mlieBracket I X Y p) (Z p) -
      g p (mlieBracket I X Z p) (Y p) -
      g p (mlieBracket I Y Z p) (X p) := by
  rw [hD.compatible hX hY hZ p hp, hD.compatible hY hX hZ p hp, hD.compatible hZ hX hY p hp,
    ← hD.torsion hX hY p hp, ← hD.torsion hX hZ p hp, ← hD.torsion hY hZ p hp]
  simp only [map_sub, sub_apply]
  rw [hs p (Y p) (D X Z p), hs p (X p) (D Y Z p), hs p (X p) (D Z Y p)]
  ring

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

/-- Prescribe one arbitrary vector on a smooth global section. The constraint
is a singleton at the specified point and the whole fibre elsewhere. -/
theorem exists_smooth_tangent_field (p : M) (v : TangentSpace I p) :
    ∃ Z : TangentField E M, ContMDiff I (I).tangent ∞ (T% Z) ∧ Z p = v := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  letI : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let t (q : M) : Set (TangentSpace I q) := {u | ∀ h : q = p, h ▸ u = v}
  have hc : ∀ q, Convex ℝ (t q) := by
    intro q
    by_cases h : q = p
    · subst q
      have he : t p = {v} := by ext u; simp [t]
      rw [he]
      exact convex_singleton _
    · have he : t q = univ := by ext u; simp [t, h]
      rw [he]
      exact convex_univ
  have hl (q : M) : ∃ U ∈ 𝓝 q, ∃ Z : TangentField E M,
      SmoothOn Z U ∧ ∀ z ∈ U, Z z ∈ t z := by
    by_cases h : q = p
    · subst q
      obtain ⟨U, hu, he⟩ := exists_contMDiffOn_extend (k := ∞) I E v
      refine ⟨U, hu, extend E v, he, ?_⟩
      intro z _ h
      subst z
      exact extend_apply_self E v
    · refine ⟨{p}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds h, 0,
        (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, ?_⟩
      intro z hz h
      exact (hz h).elim
  obtain ⟨Z, hZ⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := ⊤) (F_fiber := E) I (TangentSpace I) t hc hl
  exact ⟨Z, Z.contMDiff, hZ p rfl⟩

/-- Full uniqueness, even if the competing connection is given only on the one
open set `U`. No assumption of compatibility with restriction is required. -/
theorem SmoothMetric.cov_unique (hg : SmoothMetric I g) (hD : IsLeviCivitaOn D g U)
    (hX : SmoothOn X U) (hY : SmoothOn Y U) (hp : p ∈ U) :
    D X Y p = hg.cov X Y p := by
  apply hg.nondegenerate p
  ext v
  obtain ⟨Z, hZ, rfl⟩ := exists_smooth_tangent_field p v
  have h₁ := hD.koszul hg.symm hX hY hZ.contMDiffOn hp
  have h₂ := (hg.isLeviCivitaOn hD.isOpen).koszul hg.symm hX hY hZ.contMDiffOn hp
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (h₁.trans h₂.symm)

/-- Existence and uniqueness of the rule on all local sections over `U`. Equality
of local representatives is read on `U`. -/
theorem SmoothMetric.leviCivita (hg : SmoothMetric I g) (ho : IsOpen U) :
    ∃ C : TangentField E M → TangentField E M → TangentField E M,
      IsLeviCivitaOn C g U ∧ ∀ D, IsLeviCivitaOn D g U →
        ∀ {X Y}, SmoothOn X U → SmoothOn Y U → ∀ p ∈ U, D X Y p = C X Y p :=
  ⟨hg.cov, hg.isLeviCivitaOn ho, fun _ hD _ _ hX hY _ hp => hg.cov_unique hD hX hY hp⟩

end Curvature
