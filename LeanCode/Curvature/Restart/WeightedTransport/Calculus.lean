import Curvature.Restart.WeightedTransport.Basic

/-!
# Spatial calculus on the exterior

Keep an exact scalar partial alongside differentiability while
expanding the evolution and momentum equations. Spatial partials
commute at every point of the open exterior.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Transport

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_part {f : X → E} (hf : ContDiffOn ℝ ∞ f (exterior R)) (i : Idx) :
    ContDiffOn ℝ ∞ (part i f) (exterior R) :=
  (hf.fderiv_of_isOpen (exterior R).isOpen (by simp)).clm_apply contDiffOn_const

theorem diff {f : X → E} (hf : ContDiffOn ℝ ∞ f (exterior R)) (hx : x ∈ exterior R) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt ((exterior R).isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem exchange {f : X → E} (hf : ContDiffOn ℝ ∞ f (exterior R)) (hx : x ∈ exterior R)
    (i j : Idx) : part i (part j f) x = part j (part i f) x := by
  have hc : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt ((exterior R).isOpen.mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  obtain ⟨ha,hb⟩ := GeometryBackground.mixed_second hc (axis i) (axis j)
  exact ha.trans (hb.trans (GeometryBackground.mixed_second hc (axis j) (axis i)).1.symm)

theorem third {f : X → E} (hf : ContDiffOn ℝ ∞ f (exterior R)) (hx : x ∈ exterior R)
    (p i j : Idx) : part p (part i (part j f)) x = part j (part p (part i f)) x := by
  have he : part i (part j f) =ᶠ[𝓝 x] part j (part i f) :=
    ((exterior R).isOpen.eventually_mem hx).mono fun _ hy => exchange hf hy i j
  exact (DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (axis p)).trans
    (exchange (smooth_part hf i) hx p j)

theorem part_congr {f h : X → E} (hx : x ∈ exterior R)
    (he : EqOn f h (exterior R)) (i : Idx) : part i f x = part i h x :=
  DFunLike.congr_fun ((he.eventuallyEq_of_mem ((exterior R).isOpen.mem_nhds hx)).fderiv_eq
    (𝕜 := ℝ)) (axis i)

def Diff (p : Idx) (x : X) (f : X → ℝ) (a : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ part p f x = a

namespace Diff
variable {f h : X → ℝ} {a b : ℝ} {p : Idx}

theorem of_smooth (hf : ContDiffOn ℝ ∞ f (exterior R)) (hx : x ∈ exterior R) (p : Idx) :
    Diff p x f (part p f x) := ⟨diff hf hx,rfl⟩

theorem add (hf : Diff p x f a) (hh : Diff p x h b) :
    Diff p x (fun y => f y + h y) (a+b) := by
  refine ⟨hf.1.add hh.1,?_⟩
  rw [← hf.2,← hh.2,part,fderiv_fun_add hf.1 hh.1]
  rfl

theorem sub (hf : Diff p x f a) (hh : Diff p x h b) :
    Diff p x (fun y => f y - h y) (a-b) := by
  refine ⟨hf.1.sub hh.1,?_⟩
  rw [← hf.2,← hh.2,part,fderiv_fun_sub hf.1 hh.1]
  rfl

theorem mul (hf : Diff p x f a) (hh : Diff p x h b) :
    Diff p x (fun y => f y * h y) (a * h x + f x * b) := by
  refine ⟨hf.1.mul hh.1,?_⟩
  rw [← hf.2,← hh.2,part,fderiv_fun_mul hf.1 hh.1,add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,part,part,add_comm,mul_comm (h x)]

theorem scale (c : ℝ) (hf : Diff p x f a) :
    Diff p x (fun y => c * f y) (c*a) := by
  refine ⟨hf.1.const_mul c,?_⟩
  rw [← hf.2,part,fderiv_const_mul hf.1]
  rfl

theorem neg (hf : Diff p x f a) : Diff p x (fun y => -f y) (-a) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sum {F : Idx → X → ℝ} {A : Idx → ℝ} (h : ∀ i, Diff p x (F i) (A i)) :
    Diff p x (fun y => ∑ i, F i y) (∑ i, A i) := by
  refine ⟨DifferentiableAt.fun_sum fun i _ => (h i).1,?_⟩
  rw [part,fderiv_fun_sum (fun i _ => (h i).1),sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end Diff

theorem K_apply (hk : ContDiffOn ℝ ∞ k (exterior R)) (hx : x ∈ exterior R)
    (p i j : Idx) : K k p i j x = part p k x i j :=
  RicciCoordinates.part_coord (diff hk hx) p i j

theorem H_apply (hg : ContDiffOn ℝ ∞ g (exterior R)) (hx : x ∈ exterior R)
    (p r i j : Idx) : H g p r i j x = (1/2:ℝ) * hess g x p r i j := by
  have he : EqOn (part r (fun y => g y i j)) (fun y => part r g y i j) (exterior R) :=
    fun _ hy => K_apply hg hy r i j
  rw [H,part_congr hx he,RicciCoordinates.part_coord (diff (smooth_part hg r) hx)]
  rfl

theorem smooth_K (hk : ContDiffOn ℝ ∞ k (exterior R)) (p i j : Idx) :
    ContDiffOn ℝ ∞ (K k p i j) (exterior R) :=
  smooth_part (RicciCoordinates.coord_regular hk i j) p

theorem smooth_H (hg : ContDiffOn ℝ ∞ g (exterior R)) (p r i j : Idx) :
    ContDiffOn ℝ ∞ (H g p r i j) (exterior R) :=
  contDiffOn_const.mul (smooth_part (smooth_K hg r i j) p)

theorem H_deriv (hg : ContDiffOn ℝ ∞ g (exterior R)) (hx : x ∈ exterior R)
    (p r t i j : Idx) : part p (H g r t i j) x = part r (H g p t i j) x := by
  have h := smooth_K hg t i j
  have ha := ((Diff.of_smooth (smooth_part h r) hx p).scale (1/2)).2
  have hb := ((Diff.of_smooth (smooth_part h p) hx r).scale (1/2)).2
  exact ha.trans ((congrArg ((1/2:ℝ) * ·) (exchange h hx p r)).trans hb.symm)

end Transport
end Curvature.Restart.Exterior
