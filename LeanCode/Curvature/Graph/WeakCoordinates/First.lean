import Curvature.Graph.WeakCoordinates.Approximation

/-!
# First weak derivatives under a change of labels

For `st:fm030-1:weak-coordinates`, first transport each component
of the differential to the image of the compact test support.
The same approximation gives both sides of integration by parts.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph
open Sobolev
open Green (LocalLp)
open Harmonic.FixedChart (Strong)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}

def compFirst (P : OpenPartialHomeomorph X X) (A : X → X →L[ℝ] E) (x : X) :=
  (A (P x)).comp (fderiv ℝ P x)

theorem compFirst_apply (x v : X) :
    compFirst P A x v = A (P x) (fderiv ℝ P x v) := rfl

def entry (P : OpenPartialHomeomorph X X) (i j : Fin 3) (x : X) : ℝ :=
  fderiv ℝ P x (axis i) j

theorem entry_smooth (hP : ContDiffOn ℝ ∞ P P.source) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (entry P i j) P.source :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
    ((hP.fderiv_of_isOpen P.open_source (by simp)).clm_apply contDiffOn_const)

theorem compFirst_sum (P : OpenPartialHomeomorph X X) (A : X → X →L[ℝ] E)
    (i : Fin 3) (x : X) :
    compFirst P A x (axis i) = ∑ j : Fin 3, entry P i j x • A (P x) (axis j) :=
  applied_sum (A (P x)) (fderiv ℝ P x (axis i))

theorem WeakOne.local_first (h : WeakOne (tgt P) p f A)
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target) (i : Fin 3) :
    LocalLp volume P.source p (fun x => compFirst P A x (axis i)) := by
  intro K hK hk
  simp_rw [compFirst_sum]
  exact memLp_finsetSum _ (fun j _ =>
    (local_comp hi (h.first j) K hK hk).smul (local_continuous (Ω := src P) (p := ⊤)
      (entry_smooth hP i j).continuousOn K hK hk))

theorem strong_first {u : ℕ → X → E}
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target)
    (hk : IsCompact K) (hK : K ⊆ P.source)
    (hu : ∀ i : Fin 3, Strong (volume.restrict (P '' K)) 2
      (fun n x => fderiv ℝ (u n) x (axis i)) (fun x => A x (axis i)))
    (i : Fin 3) :
    Strong (volume.restrict K) 2 (fun n x => compFirst P (fderiv ℝ (u n)) x (axis i))
      (fun x => compFirst P A x (axis i)) := by
  simp_rw [compFirst_sum]
  exact Strong.sum (fun j => strong_smul (strong_comp hi hk hK (hu j))
    (local_continuous (Ω := src P) (p := ⊤) (entry_smooth hP i j).continuousOn K hK hk))

theorem WeakOne.comp [CompleteSpace E] (h : WeakOne (tgt P) p f A) (hp : 2 ≤ p)
    (hP : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target) :
    WeakOne (src P) p (f ∘ P) (compFirst P A) := by
  have h₁ : 1 ≤ p := le_trans (by norm_num) hp
  have hval := local_comp hi h.value
  have hgrad := h.local_first hP hi
  refine ⟨hval,hgrad,fun i =>
    ⟨(Green.localLp_one_iff P.open_source).mp (hval.mono_exponent h₁),
      (Green.localLp_one_iff P.open_source).mp ((hgrad i).mono_exponent h₁),?_⟩⟩
  intro φ
  let K := tsupport φ
  have hk : IsCompact K := φ.hasCompactSupport
  have hK : K ⊆ P.source := φ.tsupport_subset
  obtain ⟨hc,hs⟩ := compact_image hk hK
  obtain ⟨u,hu,h₀,hd⟩ := h.compact_approximation hp hc hs
  have hφ : tsupport (testD [axis i] φ) ⊆ K := by
    have he : ⇑(testD [axis i] φ) = fun x => fderiv ℝ φ x (axis i) :=
      funext fun _ => testD_cons _ _ _ _
    rw [he]
    exact tsupport_fderiv_apply_subset ℝ _
  have hx := strong_test (strong_first hP hi hk hK hd i) φ Subset.rfl
  have hy := (strong_test (strong_comp hi hk hK h₀) (testD [axis i] φ) hφ).const_smul
    ((-1:ℝ) ^ [axis i].length)
  refine tendsto_nhds_unique hx (hy.congr' (.of_forall fun n => ?_))
  have hs' : ContDiffOn ℝ 1 (u n ∘ P) (src P) :=
    ((hu n).of_le (by simp)).comp_contDiffOn (hP.of_le (by simp))
  have he : EqOn (fderiv ℝ (u n ∘ P)) (compFirst P (fderiv ℝ (u n))) P.source := fun x hx =>
    fderiv_comp _ ((hu n).differentiable (by simp) _)
      ((hP.contDiffAt (P.open_source.mem_nhds hx)).differentiableAt (by simp))
  exact (((WeakOne.classical (p := 2) hs').congr (fun _ _ => rfl) he).weak i).equation φ
    |>.symm

end Curvature.Graph
