import Curvature.Bel.LevelCoordinate
import Curvature.Bel.Boundary.Spacelike

/-!
# Restrict the time function to the null hypersurface

For `st:bel:boundary` (c), the normalized null generator is tangent
to the hypersurface and the lapse times this generator has unit
clock derivative. Use this nonzero derivative at each interior point.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,E)
abbrev Plane := Sobolev.Domain 2
abbrev Box := ℝ × Plane

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W T : Along J j}
    {t n : M → ℝ} {p : M}

structure Slicing (I : ModelWithCorners ℝ E H) (g : BilinearField J N)
    (W T : Along J j) (t n : M → ℝ) : Prop where
  smooth : ContMDiff I R ∞ t
  continuous : Continuous n
  positive : ∀ p, 0 < n p
  null : ∀ p, g (j p) (W p) (W p) = 0
  unit : ∀ p, g (j p) (T p) (T p) = -1
  normalized : ∀ p, g (j p) (T p) (W p) = -1
  clock : ∀ p, ∀ v : TangentSpace I p,
    g (j p) (T p) (mfderiv I J j p v) = -n p * mvfderiv I t p v

theorem Slicing.of_ambient (h : Surface I J g j W)
    {t n : N → ℝ} (ht : ∀ p, ContMDiffAt J R ∞ t (j p))
    (hn : ∀ p, ContinuousAt n (j p)) (hp : ∀ p, 0 < n (j p))
    (hw : ∀ p, g (j p) (W p) (W p) = 0)
    (hu : ∀ p, g (j p) (T p) (T p) = -1)
    (he : ∀ p, -g (j p) (T p) (W p) = 1)
    (hd : ∀ p, ∀ v : TangentSpace J (j p), g (j p) (T p) v = -n (j p) * mvfderiv J t (j p) v) :
    Slicing I g W T (t ∘ j) (n ∘ j) := by
  refine ⟨fun p => (ht p).comp p (h.smooth p),continuous_iff_continuousAt.mpr
    (fun p => (hn p).comp (h.smooth.continuous.continuousAt (x := p))),hp,hw,hu,
    fun p => neg_eq_iff_eq_neg.mp (he p),fun p v => ?_⟩
  have hc : mvfderiv I (t ∘ j) p v =
      mvfderiv J t (j p) (mfderiv I J j p v) :=
    mfderiv_comp_apply p ((ht p).mdifferentiableAt (by simp))
      (h.smooth.mdifferentiable (by simp) p) v
  rw [hc]
  exact hd _ _

theorem Slicing.regular (σ : Slicing I g W T t n) (h : Surface I J g j W) (p : M) :
    mfderiv I R t p ≠ 0 := by
  have hw : W p ∈ LinearMap.range (mfderiv I J j p).toLinearMap := by
    rw [h.tangent,LinearMap.mem_ker]
    exact σ.null p
  obtain ⟨u,hu⟩ := hw
  change mfderiv I J j p u = W p at hu
  have he := σ.clock p u
  rw [hu,σ.normalized] at he
  intro hz
  change mvfderiv I t p = 0 at hz
  rw [hz,zero_apply,mul_zero] at he
  norm_num at he

abbrev Adapted (I : ModelWithCorners ℝ E H) (p : M) (t : M → ℝ) :=
  LevelCoordinate.Chart I Plane p univ t

theorem Slicing.chart [IsManifold I ∞ M] (σ : Slicing I g W T t n) (h : Surface I J g j W)
    (hp : I.IsInteriorPoint p) : Nonempty (Adapted I p t) := by
  obtain ⟨C,_⟩ := LevelCoordinate.manifold (n := 2) hp isOpen_univ
    (mem_univ p) σ.smooth.contMDiffOn (σ.regular h p)
  exact ⟨C⟩

namespace Adapted

variable (C : Adapted I p t) {z : Box}

def domain : Set Box := Ioo C.a C.b ×ˢ C.Y

theorem open_domain : IsOpen C.domain := isOpen_Ioo.prod C.openY

theorem domain_eq : C.domain = C.e.target := C.target.symm

def spatialChart : OpenPartialHomeomorph E M :=
  (prependTime 2).symm.toHomeomorph.toOpenPartialHomeomorph.trans C.e.symm

theorem target : C.spatialChart.target = C.e.source :=
  inter_eq_left.mpr fun _ _ => trivial

def coordinates : MetricCoordinates I M :=
  MetricCoordinates.ofOpen C.spatialChart
    ((C.inverse.of_le (by simp)).comp
      (prependTime 2).symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2))
    ((prependTime 2).contDiff.contMDiff.comp_contMDiffOn
      ((C.smooth.of_le (by simp)).mono inter_subset_left))

theorem source_open : IsOpen C.coordinates.source := C.spatialChart.open_source

theorem source : C.coordinates.source = prependTime 2 '' C.domain := by
  ext x
  constructor
  · intro hx
    exact ⟨(prependTime 2).symm x,C.domain_eq.ge hx.2,(prependTime 2).apply_symm_apply x⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨trivial,?_⟩
    change (prependTime 2).symm (prependTime 2 z) ∈ C.e.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact C.domain_eq.le hz

theorem source_mem (hz : z ∈ C.domain) : prependTime 2 z ∈ C.coordinates.source :=
  C.source.ge (mem_image_of_mem _ hz)

theorem param_eq (z : Box) : C.coordinates.toFun (prependTime 2 z) = C.e.symm z :=
  congrArg C.e.symm ((prependTime 2).symm_apply_apply z)

theorem time_coordinate {x : E} (hx : x ∈ C.coordinates.source) : t (C.coordinates.toFun x) = x 0 := by
  obtain ⟨⟨u,y⟩,hz,rfl⟩ := C.source.le hx
  rw [C.param_eq]
  exact (C.level hz.1 hz.2).trans (prependTime_first u y).symm

theorem time_derivative (ht : ContMDiff I R ∞ t) {x : E} (hx : x ∈ C.coordinates.source)
    (u : E) : mvfderiv I t (C.coordinates.toFun x) (C.coordinates.paramD x u) = u 0 := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he : t ∘ C.coordinates.toFun =ᶠ[𝓝 x] L :=
    (C.source_open.eventually_mem hx).mono fun _ hy => C.time_coordinate hy
  have hd := (C.coordinates.parametrization.contMDiffAt
    (C.source_open.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hh := he.mfderiv_eq (I := S) (I' := R)
  rw [mfderiv_comp _ (ht.mdifferentiable (by simp) _) hd,mfderiv_eq_fderiv,L.fderiv] at hh
  rw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds (C.source_open.mem_nhds hx)]
  exact DFunLike.congr_fun hh u

end Adapted
end Curvature.Bel.Boundary
