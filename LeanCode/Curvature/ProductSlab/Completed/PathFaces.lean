import Curvature.ProductSlab.Completed.PathValues
import Curvature.ProductSlab.Completed.Solutions

/-!
# Face derivatives of the completed waves

For `st:restart:completed-wave:evolution`. For a curve of classes the face norm is defined through
the weak derivatives `(∇_P,ℓ)` of the local `H¹` traces of its joint Borel representatives. For a
path in `C(I;E₀)` or `C(I;E_*)` which is a limit of smooth waves the pairs for φ, respectively for
the three functions `e_iφ`, exist on all faces, and the smooth face norms converge to them.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Framed (frameD_smooth frameD_sub frameD_congr strip_timeD_congr)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Square Energy Graph leafVolume sizeZ sizeOne sizeTwo)
open Wave.Normal (strip)

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

section Curves

variable {ι : Type*} [Fintype ι] {u : ι → ℝ → Space → ℂ} {f f' : ι → ℝ × Space → ℂ}

theorem Joint.open_ae {a b : ℝ} {F : ℝ → Space → ℂ} {f g : ℝ × Space → ℂ} (hf : Joint a b F f)
    (hg : Joint a b F g) : f =ᵐ[volume.restrict (openStrip a b)] g :=
  ae_restrict_of_ae_restrict_of_subset openStrip_subset (hf.strip_ae hg)

/-- The supremum over all faces of `‖∇_Pu‖_{L²(dν_H)} + ‖ℓu‖_{L²(dν_H)}` for the local traces of an
array of curves of classes. The value does not depend on the joint Borel representatives. -/
def Data.curveFaces (D : Data S) (W : Window S) (u : ι → ℝ → Space → ℂ) : ℝ≥0∞ :=
  ⨅ (f : ι → ℝ × Space → ℂ) (_ : ∀ i, Joint W.a W.b (u i) (f i)), D.weakFaces W f

theorem weakFaces_congr (h : ∀ i, f i =ᵐ[volume.restrict (openStrip W.a W.b)] f' i) :
    D.weakFaces W f = D.weakFaces W f' :=
  iSup_congr fun H => H.weakNorm_congr h

theorem curveFaces_eq (hf : ∀ i, Joint W.a W.b (u i) (f i)) :
    D.curveFaces W u = D.weakFaces W f := by
  refine le_antisymm (iInf_le_of_le f (iInf_le _ hf)) (le_iInf fun f' => le_iInf fun hf' => ?_)
  exact (weakFaces_congr fun i => (hf i).open_ae (hf' i)).le

/-- Finite face norms give the weak derivative pairs on every face. -/
theorem curve_pairs (hf : ∀ i, Joint W.a W.b (u i) (f i)) (h : D.curveFaces W u < ⊤)
    (H : Face D W) : ∃ U V, H.WeakPair f U V ∧
      eLpNorm U 2 H.measure + eLpNorm V 2 H.measure ≤ D.curveFaces W u := by
  rw [curveFaces_eq hf] at h ⊢
  have h₁ : H.weakNorm f ≤ D.weakFaces W f := le_iSup (fun H : Face D W => H.weakNorm f) H
  obtain ⟨U,V,p⟩ := Face.weakPair_of_finite (h₁.trans_lt h)
  exact ⟨U,V,p,p.norm_eq.symm.trans_le h₁⟩

end Curves

section Norms

variable {θ : Ioc (0:ℝ) 1}

/-- The curves `e_iφ` of a path in `C(I;E_*)`. -/
def Data.frameCurves (D : Data S) (W : Window S) (y : C(Icc W.a W.b, Graph θ)) (i : Fin 3) (t : ℝ) :
    Space → ℂ := D.firstAt t (Graph.position (y (projIcc W.a W.b W.lt.le t))) i

/-- The face part of the first energy of a path in `C(I;E₀)`. -/
def Data.positionFaces (D : Data S) (W : Window S) (y : C(Icc W.a W.b, Energy)) : ℝ≥0∞ :=
  D.curveFaces W fun _ : Unit => energyPosition W.lt.le y

/-- The face part `sup_H(‖∇_P(dφ)‖ + ‖ℓ(dφ)‖)` of the norm Y of a path in `C(I;E_*)`. -/
def Data.frameFaces (D : Data S) (W : Window S) (y : C(Icc W.a W.b, Graph θ)) : ℝ≥0∞ :=
  D.curveFaces W (D.frameCurves W y)

/-- The norm Y of a path in `C(I;E_*)`. -/
def Data.pathY (D : Data S) (W : Window S) (y : C(Icc W.a W.b, Graph θ)) : ℝ≥0∞ :=
  (⨆ t : W.J, D.arraySize t (y t)) + D.frameFaces W y

/-- The norm Z of a path in `C(I;E_*)`. -/
def Data.pathZ (D : Data S) (W : Window S) (y : C(Icc W.a W.b, Graph θ)) : ℝ≥0∞ :=
  ⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (y t))

theorem frame_joint {y : C(Icc W.a W.b, Graph θ)} {g : Fin 3 → ℝ × Space → ℂ}
    (hg : ∀ a, Joint W.a W.b (graphGradient W.lt.le y a) (g a)) (i : Fin 3) :
    ∃ f, Joint W.a W.b (D.frameCurves W y i) f ∧
      f =ᵐ[volume.restrict (openStrip W.a W.b)] fun z => ∑ a, D.legAt i z a • g a z := by
  have hs : MeasurableSet (strip W.a W.b : Set (ℝ × Space)) := measurableSet_Icc.prod .univ
  let c (a : Fin 3) : ℝ × Space → ℝ := (strip W.a W.b).piecewise (fun z => D.legAt i z a) 0
  have hc (a : Fin 3) : Measurable (c a) := ContinuousOn.measurable_piecewise
    (D.leg_component W i a).continuousOn continuousOn_const hs
  have he (a : Fin 3) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) : c a z = D.legAt i z a :=
    piecewise_eq_of_mem _ _ _ hz
  refine ⟨fun z => ∑ a, c a z • g a z,⟨Finset.measurable_fun_sum _ fun a _ =>
    (hc a).smul (hg a).measurable,?_⟩,?_⟩
  · filter_upwards [ae_all_iff.mpr fun a => (hg a).slices,ae_restrict_mem measurableSet_Icc]
      with t ht hm
    filter_upwards [ae_all_iff.mpr ht] with x hx
    have h : ∑ a, c a (t,x) • g a (t,x) =
        ∑ a, D.legAt i (t,x) a • graphGradient W.lt.le y a t x :=
      Finset.sum_congr rfl fun a _ => by rw [he a (z := (t,x)) ⟨hm,mem_univ x⟩,hx a]
    exact h
  · filter_upwards [ae_restrict_mem (openStrip W.a W.b).isOpen.measurableSet] with z hz
    exact Finset.sum_congr rfl fun a _ => by rw [he a (openStrip_subset hz)]

theorem frameFaces_eq {y : C(Icc W.a W.b, Graph θ)} {g : Fin 3 → ℝ × Space → ℂ}
    (hg : ∀ a, Joint W.a W.b (graphGradient W.lt.le y a) (g a)) :
    D.frameFaces W y = D.weakFaces W fun i z => ∑ a, D.legAt i z a • g a z := by
  choose f hf he using frame_joint (D := D) hg
  exact (curveFaces_eq hf).trans (weakFaces_congr he)

end Norms

/-- The derivative arrays on a face only depend on the values on the closed strip. -/
theorem Face.arrays_congr {ι : Type*} {f g : ι → ℝ × Space → ℂ} (H : Face D W)
    (h : ∀ i, EqOn (f i) (g i) (Wave.Normal.strip W.a W.b)) :
    H.gradArray f = H.gradArray g ∧ H.rayValues f = H.rayValues g := by
  have h₁ (i : ι) (k : Fin 3) (q : W.J × Space) :
      D.frameD k (f i) (incl q) = D.frameD k (g i) (incl q) := frameD_congr (h i) k (incl_strip q)
  have h₂ (i : ι) (q : W.J × Space) : Wave.Normal.timeD W.a W.b (f i) (incl q) =
      Wave.Normal.timeD W.a W.b (g i) (incl q) := strip_timeD_congr (h i) (incl_strip q)
  constructor
  · refine funext fun q => PiLp.ext fun a => ?_
    change H.gradOf (f a.1) a.2 q = H.gradOf (g a.1) a.2 q
    simp only [Face.gradOf,h₁]
  · refine funext fun q => PiLp.ext fun i => ?_
    change H.rayOf (f i) q = H.rayOf (g i) q
    simp only [Face.rayOf,h₁,h₂]

section Limits

variable {hc : CommonChart D W Λ K ε M η} {f : ℕ → ℝ × Space → ℂ}
  {h : ∀ j, StripField W.a W.b (f j)}

/-- The pairs `(∇_P,ℓ)` of the trace of φ on all faces and the convergence of the smooth ones. -/
theorem EnergyCompletion.faces_limit {F : SumForcing W.a W.b} {y : C(Icc W.a W.b, Energy)}
    (k : EnergyCompletion hc h F y) {φ : ℝ × Space → ℂ}
    (hφ : Joint W.a W.b (energyPosition W.lt.le y) φ) :
    ∃ (U : Face D W → W.J × Space → EuclideanSpace ℂ (Unit × Fin 3))
      (V : Face D W → W.J × Space → EuclideanSpace ℂ Unit),
      (∀ H : Face D W, H.WeakPair (fun _ : Unit => φ) (U H) (V H)) ∧
      Tendsto (fun j => ⨆ H : Face D W,
        (eLpNorm (fun q => H.gradArray (fun _ : Unit => f j) q - U H q) 2 H.measure +
          eLpNorm (fun q => H.rayValues (fun _ : Unit => f j) q - V H q) 2 H.measure))
        atTop (𝓝 0) ∧
      Tendsto (fun j => D.firstFaces W (f j ∘ incl : W.J × Space → ℂ)) atTop
        (𝓝 (D.positionFaces W y)) := by
  obtain ⟨_,w,g,e⟩ := energy_fields W.lt.le y
  have l := k.interior φ w g ⟨hφ,e.velocity,e.gradient⟩
  have hf (j) : ContDiffOn ℝ ∞ (f j) (strip W.a W.b) := (h j).smooth
  obtain ⟨U,V,h₁,h₂,h₃⟩ := D.pair_limit (f := fun j (_ : Unit) => f j) (h := fun _ : Unit => φ)
    (fun j _ => hf j) (fun _ => l) (fun j => (first_pair (hf j) hc.cut).symm.trans_lt
      (le_add_self.trans_lt (hc.energy (h j).tests).1.first))
    (k.faces.congr fun p => first_pair ((hf p.1).sub (hf p.2)) hc.cut)
  refine ⟨U,V,h₁,h₂,?_⟩
  rw [Data.positionFaces,curveFaces_eq fun _ => hφ]
  exact h₃.congr fun j => (first_pair (hf j) hc.cut).symm

/-- The pairs `(∇_P,ℓ)` of the traces of `e_iφ` on all faces and the convergence of the smooth
ones. -/
theorem GraphCompletion.faces_limit {F : HomForcing W.a W.b}
    {y : C(Icc W.a W.b, Graph (chartWeight η))} (k : GraphCompletion hc h F y)
    {g : Fin 3 → ℝ × Space → ℂ} (hg : ∀ a, Joint W.a W.b (graphGradient W.lt.le y a) (g a)) :
    ∃ (U : Face D W → W.J × Space → EuclideanSpace ℂ (Fin 3 × Fin 3))
      (V : Face D W → W.J × Space → EuclideanSpace ℂ (Fin 3)),
      (∀ H : Face D W, H.WeakPair (fun i z => ∑ a, D.legAt i z a • g a z) (U H) (V H)) ∧
      Tendsto (fun j => ⨆ H : Face D W,
        (eLpNorm (fun q => H.gradArray (fun i => D.frameD i (f j)) q - U H q) 2 H.measure +
          eLpNorm (fun q => H.rayValues (fun i => D.frameD i (f j)) q - V H q) 2 H.measure))
        atTop (𝓝 0) ∧
      Tendsto (fun j => D.graphFaces W (f j ∘ incl : W.J × Space → ℂ)) atTop
        (𝓝 (D.frameFaces W y)) := by
  obtain ⟨φ,w,_,m,H,e⟩ := graph_fields W.lt.le y
  obtain ⟨F',hF⟩ := joint_value (Lp.aestronglyMeasurable F)
  choose P l using (k.fields φ w F' g m H ⟨e.position,e.velocity,hg,e.velocityGradient,e.second⟩
    hF).2.2.1
  have hf (j) : ContDiffOn ℝ ∞ (f j) (strip W.a W.b) := (h j).smooth
  have hd (j i) : ContDiffOn ℝ ∞ (D.frameD i (f j)) (strip W.a W.b) := frameD_smooth (hf j) i
  have he (p : ℕ × ℕ) : D.graphFaces W (waveDifference W f p) =
      D.pairFaces W fun i z => D.frameD i (f p.1) z - D.frameD i (f p.2) z := by
    refine (graph_pair ((hf p.1).sub (hf p.2)) hc.cut).trans ?_
    have h₀ (i : Fin 3) : EqOn (D.frameD i fun q => f p.1 q - f p.2 q)
        (fun z => D.frameD i (f p.1) z - D.frameD i (f p.2) z) (strip W.a W.b) := fun z hz =>
      frameD_sub (hf p.1) (hf p.2) i hz
    exact iSup_congr fun H => by rw [(H.arrays_congr h₀).1,(H.arrays_congr h₀).2]
  obtain ⟨U,V,h₁,h₂,h₃⟩ := D.pair_limit (f := fun j i => D.frameD i (f j)) hd l
    (fun j => (graph_pair (hf j) hc.cut).symm.trans_lt
      (le_add_self.trans_lt (hc.energy (h j).tests).1.Y)) (k.faces.congr he)
  refine ⟨U,V,h₁,h₂,?_⟩
  rw [frameFaces_eq hg]
  exact h₃.congr fun j => (graph_pair (hf j) hc.cut).symm

end Limits
end Curvature.ProductSlab
