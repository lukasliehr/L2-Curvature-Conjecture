import Curvature.Optical.Massive.Data.Basic
import Curvature.Optical.Massive.Lists.Map

/-!
# The finite direct sum of the actual tensor graphs

The pivot is a single list-valued L² space for the common area
measure. The graph norm uses a Hilbert direct sum of the real
closed connection graphs. Simultaneous test sequences are dense
even for the empty family.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι] {K : ℝ} (L : Leaf K)

abbrev FullPivot (p q : ι → ℕ) := Lp (Ambient p q) 2 L.P.μ
abbrev FullGraph (p q : ι → ℕ) := PiLp 2 fun i => L.Space (p i + q i)
abbrev Tests (p q : ι → ℕ) := ∀ i, Test (p i + q i)

namespace Graph

variable {p q : ι → ℕ}

def pack (f : Tests p q) (x : X) : Ambient p q := WithLp.toLp 2 fun i => f i x

theorem pack_smooth (f : Tests p q) : ContDiff ℝ ∞ (pack f) :=
  (contDiff_piLp 2).mpr fun i => (f i).contDiff

theorem pack_compact (f : Tests p q) : HasCompactSupport (pack f) := by
  refine HasCompactSupport.intro (K := ⋃ i, tsupport (f i))
    (isCompact_iUnion fun i => (f i).hasCompactSupport) ?_
  intro x hx
  exact PiLp.ext fun i => image_eq_zero_of_notMem_tsupport (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))

def tests {u : X → Ambient p q} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    Tests p q := fun i =>
  ⟨fun x => u x i,(contDiff_piLp 2).mp hu i,
    hk.comp_left (g := fun w : Ambient p q => w i) rfl,Set.subset_univ _⟩

theorem pack_tests {u : X → Ambient p q} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    pack (tests hu hk) = u := rfl

def lift (f : Tests p q) : FullGraph L p q := WithLp.toLp 2 fun i => L.lift (f i)

omit [Fintype ι] in
theorem lift_sub (f g : Tests p q) : lift L (f-g) = lift L f - lift L g :=
  PiLp.ext fun i => L.lift_sub (f i) (g i)

omit [Fintype ι] in
theorem approximate (u : FullGraph L p q) :
    ∃ f : ℕ → Tests p q, Tendsto (fun n => lift L (f n)) atTop (𝓝 u) := by
  choose v hv using fun i => L.approximate (u i)
  refine ⟨fun n i => v i n,?_⟩
  have ht : Tendsto (fun n i => L.lift (v i n)) atTop (𝓝 u.ofLp) := tendsto_pi_nhds.mpr hv
  exact ((PiLp.continuous_toLp 2 _).tendsto u.ofLp).comp ht

theorem norm_sq (u : FullGraph L p q) : ‖u‖^2 = ∑ i, ‖u i‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

def inclusion (p q : ι → ℕ) : FullGraph L p q →L[ℝ] FullPivot L p q :=
  Sums.map (H := fun i => L.Space (p i + q i)) (fun i => L.include₁ (p i + q i))
    (fun _ => L.include₁_bound _)

theorem inclusion_part (u : FullGraph L p q) (i : ι) :
    Sums.part i (inclusion L p q u) = L.include₁ _ (u i) :=
  Sums.map_part (fun k => L.include₁ (p k + q k)) (fun _ => L.include₁_bound _) u i

theorem injective (p q : ι → ℕ) : Function.Injective (inclusion L p q) :=
  Sums.map_injective (H := fun i => L.Space (p i + q i))
    (fun k => L.include₁ (p k + q k)) (fun _ => L.include₁_bound _) (fun _ => L.include₁_injective _)

theorem inclusion_lift (f : Tests p q) :
    ⇑(inclusion L p q (lift L f)) =ᵐ[L.P.μ] pack f :=
  Sums.map_ae (fun k => L.include₁ (p k + q k)) (fun _ => L.include₁_bound _)
    (lift L f) (pack f) (fun i => L.lift_ae (f i))

end Graph
end Curvature.Optical.Massive
