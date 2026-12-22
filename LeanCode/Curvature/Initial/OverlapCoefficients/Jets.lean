import Curvature.Initial.OverlapCoefficients.Compact
import Curvature.Initial.OverlapCoefficients.Difference

/-!
# Mixed jets up to arbitrary order at the base parameter

Both the full coefficients and the errors are estimated, with the
input size attached only to the latter. No differentiated rotation
chart needs to be defined outside its own open coordinate domain.
-/

open Filter Set Matrix Metric
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Curvature.Graph (JetBound)
open Parabolic.Graph
open RicciCoordinates (Mat form)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S}

def projection : Domain →L[ℝ] Plane :=
  slopeL ∘L ContinuousLinearMap.fst ℝ Source Plane

def flatInput (u : Plane) := pack (flat u)

theorem flat_mem (u : Plane) : flatInput u ∈ Coefficient.V := by
  apply Coefficient.mem_of_positive
  rw [flatInput,G_pack (s := flat u) Matrix.isSymm_one]
  exact Matrix.PosDef.one

theorem smooth_flat : ContDiff ℝ ∞ flatInput :=
  pack.contDiff.comp (contDiff_const.prodMk
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))

theorem smooth_A₀ : ContDiff ℝ ∞ A₀ := by
  rw [← funext aMap_flat]
  exact contDiffOn_univ.mp (smooth_aMap.comp smooth_flat.contDiffOn (fun u _ => flat_mem u))

theorem smooth_F₀ : ContDiff ℝ ∞ F₀ := by
  rw [← funext fMap_flat]
  exact contDiffOn_univ.mp (smooth_fMap.comp smooth_flat.contDiffOn (fun u _ => flat_mem u))

structure Control {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → V) (b : Plane → V) (x : Domain) (m : ℕ) (C η : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  background : ContDiff ℝ ∞ b
  bounded : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ C
  error : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => f y - b (projection y)) x‖ ≤ C * η

namespace Test
variable (t : Test p)

def base := t.val.base
def weight := t.val.η
def input := t.val.joint
def flatJet := t.val.background
def matrix (y : Domain) := A (t.val.field y) y.1
def source (y : Domain) := F (t.val.field y) (t.val.second y) y.1

theorem matrix_eq : aMap ∘ t.input =ᶠ[𝓝 t.base] t.matrix := by
  filter_upwards [t.val.valid] with y hy
  exact aMap_state (Local.rotate_positive hy t.val.d.positive) _ y.1

theorem source_eq : fMap ∘ t.input =ᶠ[𝓝 t.base] t.source := by
  filter_upwards [t.val.valid] with y hy
  exact fMap_state (Local.rotate_smooth _ t.val.d.smooth_metric)
    (Local.rotate_positive hy t.val.d.positive) (Local.rotate_symm t.val.d.symmetric _) y.1

variable (p) (m : ℕ)

theorem perturbation : JetBound m (base : Test p → Domain) weight
    (fun s y => s.input y - s.flatJet y) :=
  reindex (Sample.error p m) (fun s : Test p => s.val)

theorem flat_bound : JetBound m (base : Test p → Domain) (fun _ => 1) flatJet :=
  reindex (Sample.background_jets p m) (fun s : Test p => s.val)

theorem input_bound : JetBound m (base : Test p → Domain) (fun _ => 1) input := by
  have he : JetBound m (base : Test p → Domain) (fun _ => 1)
      (fun s y => s.input y - s.flatJet y) :=
    (perturbation p m).mono (fun s => s.property.trans (threshold_mem p).2)
  exact (he.add (flat_bound p m)).congr fun s => .of_forall fun _ => sub_add_cancel _ _

theorem control {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : Coefficient.Input → V} {b : Plane → V} {f : Test p → Domain → V}
    (hφ : ContDiffOn ℝ ∞ φ Coefficient.V) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ u, φ (pack (flat u)) = b u)
    (he : ∀ s, φ ∘ s.input =ᶠ[𝓝 s.base] f s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, Control (f s) b s.base m C s.weight := by
  have hh : JetBound m (base : Test p → Domain) (fun _ => 1) f :=
    (JetBound.comp (x := base) (u := input)
      (JetBound.compact _ Coefficient.open_V (Coefficient.compactSet_compact 1 1)
        Coefficient.compactSet_subset hφ good m) (input_bound p m)).congr he
  have hd : JetBound m (base : Test p → Domain) weight
      (fun s y => f s y - b (projection y)) := by
    refine (difference Coefficient.open_V (Coefficient.compactSet_compact 1 1)
      Coefficient.compactSet_subset hφ good flat_mem
      (input_bound p m) (flat_bound p m) (perturbation p m)).congr fun s => ?_
    exact (he s).sub (.of_forall fun y => h₀ (projection y))
  obtain ⟨C,hC,h⟩ := hh.uniform
  obtain ⟨D,hD,h'⟩ := hd.uniform
  refine ⟨max C D,hC.trans (le_max_left ..),fun s => ⟨hh.smooth s,hb,?_,?_⟩⟩
  · exact fun j hj => (h s j hj).trans ((mul_one _).trans_le (le_max_left ..))
  · exact fun j hj => (h' s j hj).trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (hd.nonneg s))

theorem simultaneous :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : Test p,
      Control s.matrix A₀ s.base m C s.weight ∧ Control s.source F₀ s.base m C s.weight := by
  obtain ⟨C,hC,h⟩ := control p m smooth_aMap smooth_A₀ aMap_flat matrix_eq
  obtain ⟨D,hD,h'⟩ := control p m smooth_fMap smooth_F₀ fMap_flat source_eq
  refine ⟨max C D,hC.trans (le_max_left ..),fun s => ?_⟩
  have hn : 0 ≤ s.weight := ENNReal.toReal_nonneg
  exact ⟨⟨(h s).smooth,smooth_A₀,fun i hi => ((h s).bounded i hi).trans (le_max_left ..),
    fun i hi => ((h s).error i hi).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)⟩,
    ⟨(h' s).smooth,smooth_F₀,fun i hi => ((h' s).bounded i hi).trans (le_max_right ..),
    fun i hi => ((h' s).error i hi).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hn)⟩⟩

end Test

def C (p : Parameters S) (m : ℕ) := (Test.simultaneous p m).choose

theorem C_one (p : Parameters S) (m : ℕ) : 1 ≤ C p m :=
  (Test.simultaneous p m).choose_spec.1

theorem controls (m : ℕ) (s : Test p) :
    Control s.matrix A₀ s.base m (C p m) s.weight ∧
    Control s.source F₀ s.base m (C p m) s.weight :=
  (Test.simultaneous p m).choose_spec.2 s

end Curvature.Initial.OverlapCoefficients
