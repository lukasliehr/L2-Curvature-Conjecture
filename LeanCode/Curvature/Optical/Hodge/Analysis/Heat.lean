import Curvature.Optical.Hodge.Analysis.Leaf
import Curvature.Optical.Hodge.Analysis.Spaces

/-!
# Heat blocks on the given transported frame

Definition 76.1 (`st:hodge:setting`), part (8). Fix the profile,
including its moment order, before choosing a leaf. The real functional
calculus is applied to both real parts of a complexified list. The
two lists use the same zero convention and their Hilbert sum gives
the component length. For real data the imaginary list is zero.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge

open Sharp (X)
open Heat (Profiles)
open Heat.Parameter (Time Lists completed)
open Sharp.Frame (Leaf ListSpace)

namespace Components

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

def part (r : ℕ) (L : 𝕜 →L[ℝ] ℝ) : Components 𝕜 r →L[ℝ] ListSpace r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => WithLp.toLp 2 fun i => L (u i)
    map_add' := fun u v => PiLp.ext fun i => map_add L (u i) (v i)
    map_smul' := fun c u => PiLp.ext fun i => map_smul L c (u i) }

theorem part_apply (L : 𝕜 →L[ℝ] ℝ) (u : Components 𝕜 r) (i : Sharp.Frame.Word r) :
    part r L u i = L (u i) := rfl

theorem parts_norm (u : Components 𝕜 r) :
    ‖part r RCLike.reCLM u‖ ^ 2 + ‖part r RCLike.imCLM u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.norm_sq_eq_def (z := u i),sq,sq]; rfl

end Components

namespace Comparison

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 700000

variable (p : Profiles) {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} {H : Setting s E M} (C : Comparison H) (t : Time s)
    {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

def Q (r : ℕ) (j : ℤ) := Heat.Parameter.op (C.leaf t) r (Heat.Profile.symbol p.n j)
def P (r : ℕ) (j : ℤ) := Heat.Parameter.op (C.leaf t) r (Heat.Profile.symbol (Heat.Profile.band p.n) j)

theorem P_eq (r : ℕ) (j : ℤ) : C.P p t r j = C.Q p t r j - C.Q p t r (j-1) := by
  rw [P,Heat.Profile.band_symbol p.moments j,map_sub]
  rfl

theorem Q_flow (u : Lists r) (j : ℤ) :
    C.Q p t r j u =
      Heat.Parameter.S (C.leaf t) r ((((C.leaf t).bundle r).realForm (C.leaf t).P).flow.Q p.n j
        ((Heat.Parameter.S (C.leaf t) r).symm u)) := by
  exact congrArg (Heat.Parameter.S (C.leaf t) r)
    (DFunLike.congr_fun ((((C.leaf t).bundle r).realForm (C.leaf t).P).low_high
      p.moments j).1.symm ((Heat.Parameter.S (C.leaf t) r).symm u))

abbrev PairList (r : ℕ) := WithLp 2 (Lists r × Lists r)

def block (j : ℕ) (u : PairList r) : PairList r :=
  let A := Heat.Parameter.op (C.leaf t) r (p.h j)
  WithLp.toLp 2 (A u.ofLp.1,A u.ofLp.2)

theorem block_zero (u : PairList r) :
    C.block p t 0 u = WithLp.toLp 2 (C.Q p t r (-1) u.ofLp.1,C.Q p t r (-1) u.ofLp.2) := rfl

theorem block_succ (j : ℕ) (u : PairList r) :
    C.block p t (j+1) u = WithLp.toLp 2 (C.P p t r j u.ofLp.1,C.P p t r j u.ofLp.2) := rfl

/-- Lists in the fixed Lebesgue space as representatives of one geometric input. -/
def read (u : Lp (Components 𝕜 r) 2 (C.leaf t).P.μ) : PairList r :=
  let readPart (L : 𝕜 →L[ℝ] ℝ) := (C.leaf t).read r ((Components.part r L).compLpL 2 _ u)
  WithLp.toLp 2 (readPart RCLike.reCLM,readPart RCLike.imCLM)

/-- Change back to the area pivot on the specified leaf. -/
def areaNorm (u : PairList r) : ℝ≥0∞ :=
  ‖WithLp.toLp 2 (((C.leaf t).read r).symm u.ofLp.1, ((C.leaf t).read r).symm u.ofLp.2)‖ₑ

def admissible (H : Setting s E M) (u : Time s × X → Components 𝕜 r) (t : Time s) :=
  MemLp (fun x => u (t,x)) 2 (H.area t)

def sample (u : Time s × X → Components 𝕜 r) : PairList r :=
  C.read t (Fourier.ProductL2.slice (C.leaf t).P.μ u t)

theorem sample_zero {u : Time s × X → Components 𝕜 r} (h : ¬ admissible H u t) :
    C.sample t u = 0 := by
  rw [sample,Fourier.ProductL2.slice_zero (by rw [C.measure]; exact h)]
  simp only [read,map_zero]
  rfl

theorem sample_eq {u : Time s × X → Components 𝕜 r} (h : admissible H u t) :
    ∃ v : Lp (Components 𝕜 r) 2 (C.leaf t).P.μ,
      ⇑v =ᵐ[H.area t] (fun x => u (t,x)) ∧ C.sample t u = C.read t v := by
  refine ⟨Fourier.ProductL2.slice (C.leaf t).P.μ u t,?_,rfl⟩
  have hm : MemLp (fun x => u (t,x)) 2 (C.leaf t).P.μ := by rw [C.measure]; exact h
  exact ((H.area_ae t.property).mpr ((C.leaf t).P.ae_iff.mp (Fourier.ProductL2.coe_slice hm)))

def output (u : Time s × X → Components 𝕜 r) (j : ℕ) (t : Time s) : PairList r :=
  C.block p t j (C.sample t u)

theorem output_zero {u : Time s × X → Components 𝕜 r} (h : ¬ admissible H u t) (j : ℕ) :
    C.output p u j t = 0 := by
  rw [output,C.sample_zero t h]
  simp [block]

end Comparison
end Curvature.Optical.Hodge
