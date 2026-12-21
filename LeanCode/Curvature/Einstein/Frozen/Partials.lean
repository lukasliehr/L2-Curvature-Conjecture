import Curvature.Einstein.Frozen.Rows
import Curvature.Wave.TimeMultipliers.Mixed
import Curvature.Wave.System.Regular
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Classical derivatives for the frozen system

Use within-time and ordinary space derivatives, as in the symmetric
wave system. These are the full coordinate columns of the within
differential on relatively open subsets of a slab. Their mixed
derivatives commute also at both time faces.

See `st:einstein-a:frozen-system`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl Point dt dx RelOpen slabAxis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {D : Set (Point 3)} {u : Point 3 → E} {p : Point 3}

def partialD (T : ℝ) (u : Point 3 → E) (i : Fin 4) : Point 3 → E :=
  Fin.cases (dt T u) (fun j => dx u j) i

@[simp] theorem partialD_zero (T : ℝ) (u : Point 3 → E) : partialD T u 0 = dt T u := rfl
@[simp] theorem partialD_succ (T : ℝ) (u : Point 3 → E) (j : Fin 3) :
    partialD T u j.succ = dx u j := rfl

theorem uniqueDiff (hT : 0 < T) (hD : RelOpen T D) : UniqueDiffOn ℝ D := by
  obtain ⟨O,ho,rfl⟩ := hD
  exact (Wave.slab_uniqueDiff hT).inter ho

theorem closure_interior (hT : 0 < T) (hD : RelOpen T D) : D ⊆ closure (interior D) := by
  obtain ⟨O,ho,rfl⟩ := hD
  rw [show Wave.slab (d := 3) T ∩ O = Mixed.slab 0 T univ O by ext; simp [Wave.slab,Mixed.slab]]
  exact Mixed.slab_subset_closure_interior hT isOpen_univ ho

theorem partialD_eq (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D)
    (i : Fin 4) (hp : p ∈ D) :
    partialD T u i p = fderivWithin ℝ u D p (slabAxis i) := by
  have hd := (hu.differentiableOn (by simp) _ hp).hasFDerivWithinAt
  cases i using Fin.cases with
  | zero =>
    have hw : D ∈ 𝓝[Wave.slab T] p := by
      obtain ⟨O,ho,rfl⟩ := hD
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp.2))
    have ht := ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
      (s := Icc 0 T)
    exact ((hd.mono_of_mem_nhdsWithin hw).comp_hasDerivWithinAt p.1 ht (fun _ hs => hs)).derivWithin
      (uniqueDiffOn_Icc hT _ (hD.time_mem hp))
  | succ j =>
    have hs : HasDerivAt (fun r : ℝ => (p.1,p.2 + r • EuclideanSpace.single j 1))
        (0,EuclideanSpace.single j 1) 0 :=
      (hasDerivAt_const 0 p.1).prodMk
        (by simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single j 1)).const_add p.2))
    exact (hd.comp_hasDerivAt_of_eq 0 hs (hD.eventually_space hp j) (by simp)).deriv

theorem partialD_smooth (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D)
    (i : Fin 4) : ContDiffOn ℝ ∞ (partialD T u i) D :=
  ((hu.fderivWithin (uniqueDiff hT hD) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := slabAxis i))).congr (fun _ hp => partialD_eq hT hD hu i hp)

theorem second_eq (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D)
    (i j : Fin 4) (hp : p ∈ D) :
    partialD T (partialD T u j) i p =
      fderivWithin ℝ (fderivWithin ℝ u D) D p (slabAxis i) (slabAxis j) := by
  have hd := ((hu.fderivWithin (uniqueDiff hT hD) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableOn
    (by simp) _ hp).hasFDerivWithinAt
  have he : EqOn (partialD T u j) (fun x => fderivWithin ℝ u D x (slabAxis j)) D :=
    fun _ hx => partialD_eq hT hD hu j hx
  rw [partialD_eq hT hD (partialD_smooth hT hD hu j) i hp,
    fderivWithin_congr he (he hp),
    (hd.clm_apply (hasFDerivWithinAt_const (slabAxis j) p D)).fderivWithin (uniqueDiff hT hD _ hp)]
  simp

theorem partialD_commute (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D)
    (i j : Fin 4) (hp : p ∈ D) :
    partialD T (partialD T u j) i p = partialD T (partialD T u i) j p := by
  rw [second_eq hT hD hu i j hp,second_eq hT hD hu j i hp]
  exact ((hu p hp).isSymmSndFDerivWithinAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    (uniqueDiff hT hD) (closure_interior hT hD hp) hp).eq _ _

variable {q : ℕ} {a b : Point 3 → Eucl q} {w : Fin 3 → Point 3 → Eucl q}

theorem pack_smooth (ha : ContDiffOn ℝ ∞ a D) (hb : ContDiffOn ℝ ∞ b D)
    (hw : ∀ j, ContDiffOn ℝ ∞ (w j) D) :
    ContDiffOn ℝ ∞ (fun x => pack (a x) (b x) (fun j => w j x)) D :=
  (packL q).contDiff.comp_contDiffOn (ha.prodMk (hb.prodMk (contDiffOn_pi.mpr hw)))

theorem partialD_pack (hT : 0 < T) (hD : RelOpen T D)
    (ha : ContDiffOn ℝ ∞ a D) (hb : ContDiffOn ℝ ∞ b D)
    (hw : ∀ j, ContDiffOn ℝ ∞ (w j) D) (i : Fin 4) (hp : p ∈ D) :
    partialD T (fun x => pack (a x) (b x) (fun j => w j x)) i p =
      pack (partialD T a i p) (partialD T b i p) (fun j => partialD T (w j) i p) := by
  have h₁ := (ha.differentiableOn (by simp) _ hp).hasFDerivWithinAt
  have h₂ := (hb.differentiableOn (by simp) _ hp).hasFDerivWithinAt
  have h₃ := hasFDerivWithinAt_pi.mpr (fun j => ((hw j).differentiableOn
    (by simp) _ hp).hasFDerivWithinAt)
  have he := ((packL q).hasFDerivAt.comp_hasFDerivWithinAt p (h₁.prodMk
    (h₂.prodMk h₃))).fderivWithin (uniqueDiff hT hD _ hp)
  rw [partialD_eq hT hD (pack_smooth ha hb hw) i hp,partialD_eq hT hD ha i hp,
    partialD_eq hT hD hb i hp]
  simp_rw [fun j => partialD_eq hT hD (hw j) i hp]
  exact DFunLike.congr_fun he (slabAxis i)

end Curvature.Einstein.Frozen
