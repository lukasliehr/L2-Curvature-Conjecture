import Curvature.Optical.Transported.Metric

/-!
# A global transported chart on a broad face

Definition `st:fm096-1:broad-face`. Use the given maximal vacuum product
and the entire phase level, including both caps. The inverse coordinate
map has smooth local representatives on the ambient product. Its time
component is already fixed. All bulk section quantities use the induced
metric of this chart.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BroadFace

open ClosedData
open Sharp (X)
open Sharp.Frame (SlabField)
open Heat.Plane (Comparable)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ}

local notation "S" => 𝓘(ℝ,E)

/-- The local charts and their inverse give a diffeomorphism onto the
full level. Regularity of `x` includes the injective spatial differential,
and the time component of the parametrization is the identity. -/
structure Chart (s Λ : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] where
  time : s ∈ Ioc 0 1
  one_le : 1 ≤ Λ
  d : ClosedData 0 s E M
  full : cylinder 0 s M ⊆ d.Ω
  o : d.Oriented
  u : ℝ
  x : ℝ × X → M
  transport : Transported d univ x u
  whole : BijOn transport.Φ (cylinder 0 s X) {p ∈ cylinder 0 s M | d.U p = u}
  inverse : ∀ ρ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ z ∈ cylinder 0 s X, x z ∈ ρ.source →
    ∃ (Y : ℝ × E → X) (W : Set (ℝ × E)), IsOpen W ∧ transport.ΦIn ρ z ∈ W ∧
      ContDiffOn ℝ ∞ Y W ∧
      ∀ y ∈ cylinder 0 s X, x y ∈ ρ.source → transport.ΦIn ρ y ∈ W → Y (transport.ΦIn ρ y) = y.2
  comparison : ∀ z ∈ cylinder 0 s X, ∀ v : X,
    Λ⁻¹ * ‖v‖ ^ 2 ≤ transport.γ z v v ∧ transport.γ z v v ≤ Λ * ‖v‖ ^ 2
  lapse : ∀ z ∈ cylinder 0 s X, Λ⁻¹ ≤ transport.n z ∧ transport.n z ≤ Λ

namespace Chart

variable (H : Chart s Λ E M) {z : ℝ × X} {t : ℝ}

abbrev Φ := H.transport.Φ
abbrev Z := H.transport.Z
abbrev γ := H.transport.γ
abbrev n := H.transport.n
abbrev χ := H.transport.χ
abbrev K := H.transport.K
abbrev A := H.transport.A
abbrev Dt {r q : ℕ} (F : SlabField r q) := H.transport.Dt F

theorem on_face (hz : z ∈ cylinder 0 s X) : z ∈ H.transport.domain := ⟨hz,mem_univ _⟩

theorem mem (hz : z ∈ cylinder 0 s X) : H.Φ z ∈ H.d.domain :=
  H.transport.mem (H.on_face hz)

theorem γ_smooth : ContDiffOn ℝ ∞ H.γ (Icc 0 s ×ˢ univ) :=
  fun _ hz => (H.transport.smooth_γ (H.on_face hz)).regular hz

theorem A_smooth : ContDiffOn ℝ ∞ H.A (Icc 0 s ×ˢ univ) :=
  fun _ hz => (H.transport.smooth_A (H.on_face hz)).regular hz

theorem n_smooth : ContDiffOn ℝ ∞ H.n (Icc 0 s ×ˢ univ) :=
  fun _ hz => (H.transport.smooth_n (H.on_face hz)).regular hz

theorem χ_smooth : Sharp.Frame.Smooth s H.χ :=
  fun i j _ hz => (H.transport.smooth_χ (H.on_face hz) i j).regular hz

/-- The extension of the family off the interval is used only to have
total functions. Its values there play no role in the estimates. -/
def cut (t : ℝ) (ht : t ∈ Icc 0 s) : Comparable Λ where
  one_le := H.one_le
  g y := H.γ (t,y)
  smooth := contDiffOn_univ.mp (H.γ_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hy => ⟨ht,hy⟩)
  symm _ := H.transport.γ_symm (H.on_face (ClosedData.mem ht))
  bounds y := H.comparison (t,y) (ClosedData.mem ht)

def P (t : ℝ) : Comparable Λ :=
  if ht : t ∈ Icc 0 s then H.cut t ht else H.cut 0 ⟨le_rfl,H.time.1.le⟩

theorem P_eq (ht : t ∈ Icc 0 s) : H.P t = H.cut t ht := dif_pos ht

theorem P_g (ht : t ∈ Icc 0 s) (y : X) : (H.P t).g y = H.γ (t,y) := by
  rw [H.P_eq ht]
  rfl

theorem A_apply (hz : z ∈ cylinder 0 s X) (v w : X) :
    (H.P z.1).g z.2 (H.A z v) w = bilinear (H.K z) v w := by
  rw [H.P_g hz.1]
  exact H.transport.A_apply (H.on_face hz) v w

theorem metric_derivative (hz : z ∈ cylinder 0 s X) (v w : X) :
    HasDerivWithinAt (fun t => (H.P t).g z.2 v w)
      (2 * bilinear (H.K z) v w) (Icc 0 s) z.1 :=
  (H.transport.metric_derivative (H.on_face hz) v w).congr_of_mem
    (fun _ ht => by rw [H.P_g ht]) hz.1

include H in
theorem initial (y : X) : (0,y) ∈ cylinder 0 s X := ClosedData.mem ⟨le_rfl,H.time.1.le⟩

end Chart
end Curvature.Optical.BroadFace
