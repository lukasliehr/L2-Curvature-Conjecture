import Curvature.Initial.PhysicalVelocity.Disk

/-!
# Multiplication under the frequency integral

For `st:physical-metric:word-transfer:estimate`, apply the disk
estimate on two disjoint Borel sets. The scalar field depending
on x can be part of the kernel. It is not differentiated.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open CapArea (frame chart)
open Inversion (Amplitude)
open Differentiate (unit unit_measurable)

abbrev Kernel := Space → Space → ℂ

structure KernelBound (K : Kernel) (M : ℝ) : Prop where
  joint : Measurable (Function.uncurry K)
  integrable : ∀ x, Integrable (K x) volume
  sections : ∀ E : Set Space, MeasurableSet E →
    eLpNorm (fun x => ∫ ξ in E, K x ξ) 2 volume ≤ ENNReal.ofReal M

def modified (K : Kernel) (a : Amplitude) (x ξ : Space) := K x ξ * a (x,unit ξ)

def restricted (K : Kernel) (a : Amplitude) (S : Set Space) (x : Space) :=
  ∫ ξ in S, modified K a x ξ

def output (K : Kernel) (a : Amplitude) (x : Space) := ∫ ξ, modified K a x ξ

def diskCost : ℝ := 16 * (1+π/2)^2

theorem diskCost_pos : 0 < diskCost := by unfold diskCost; positivity

variable {K : Kernel} {M B : ℝ} {a : Amplitude} (hk : KernelBound K M)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (ha : Measurable a) (hc : Control B a)

include hk ha in
theorem modified_measurable : Measurable (Function.uncurry (modified K a)) :=
  hk.joint.mul (ha.comp (measurable_fst.prodMk (unit_measurable.comp measurable_snd)))

include hk ha hc in
theorem modified_integrable (x : Space) : Integrable (modified K a x) volume := by
  have he := (modified_measurable hk ha).comp (measurable_const (a := x) |>.prodMk measurable_id)
  refine ((hk.integrable x).norm.mul_const B).mono' he.aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [modified,norm_mul]
  exact mul_le_mul_of_nonneg_left (hc.at_unit x ξ) (norm_nonneg _)

include hk ha in
theorem restricted_measurable (S : Set Space) : Measurable (restricted K a S) :=
  (modified_measurable hk ha).stronglyMeasurable.integral_prod_right'.measurable

include hk hm hb ha hc

theorem hemisphere (ν : Sphere) {S : Set Space} (hS : MeasurableSet S) (hs : S ⊆ half ν) :
    eLpNorm (restricted K a S) 2 volume ≤ ENNReal.ofReal (4 * (1+1) * (1+π/2)^2 * B * M) := by
  let b := frame ν
  let f := fun (x : Space) (z : Rectangular.Point) => a (x,chart b z.2)
  have he : restricted K a S = fun x => ∫ ξ in S, K x ξ * f x (coordinates b ξ) := by
    funext x
    refine setIntegral_congr_fun hS fun ξ hξ => ?_
    simp only [modified,f,(halves b (hs hξ)).2]
  rw [he]
  refine Rectangular.estimate_slices (l := 0) zero_lt_one (by positivity)
    hb hm hS (coordinates_measurable b) (fun _ hx => (halves b (hs hx)).1)
    hk.joint (fun x => (hk.integrable x).integrableOn) (fun E hE _ => hk.sections E hE)
    (fun z _ => ha.comp (measurable_id.prodMk measurable_const)) ?_
  exact fun x => (hc x b).rectangular

theorem disk_estimate :
    eLpNorm (output K a) 2 volume ≤ ENNReal.ofReal (diskCost * B * M) := by
  let ν := unit 0
  have he : output K a = restricted K a (half ν) + restricted K a (half ν)ᶜ := by
    funext x
    exact (integral_add_compl (half_measurable ν) (modified_integrable hk ha hc x)).symm
  rw [he]
  refine (eLpNorm_add_le (restricted_measurable hk ha _).aestronglyMeasurable
    (restricted_measurable hk ha _).aestronglyMeasurable (by norm_num)).trans ?_
  refine (add_le_add (hemisphere hk hm hb ha hc ν (half_measurable _) (Subset.refl _))
    (hemisphere hk hm hb ha hc (-ν) (half_measurable ν).compl (other ν))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold diskCost
  congr 1
  ring

end Curvature.Initial.PhysicalVelocity
