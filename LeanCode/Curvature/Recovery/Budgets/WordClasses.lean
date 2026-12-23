import Curvature.LowReference.Words
import Curvature.ProductSlab.Sources.Arrays
import Curvature.Recovery.Budgets.Entries

/-!
# The classes `ℋ` and `𝒩` on the reference product

For Lemma `st:fd179-1:domains`. A scalar on the product `[0,S] × ℝ³` belongs to one of the classes
of `st:fd180-8:paths` if it is the restriction of such a field in the coordinates `(t,x)`. The frame
words of the Euclidean model are the ordered words of `st:fd180-8:words`. Hence `ℋ` is closed under
all words, `𝒩` is closed under `T` and `□`, and a word with a spatial letter maps `𝒩` to `ℋ`. The
entries of `A`, of the curvature and of `a` are in `ℋ`, the entries of `A₀` are in `𝒩`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.JetData

open Aggregation.CapInputs (hilbertMetric hilbertModel hilbert_lapse model_etale)
open Bel (ChartPoint ChartSmooth)
open Connection.Words (composite composite_append composite_cons)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Recovery.Budgets (hilbert_frame)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

variable {S Λ : ℝ} (D : JetData S Λ) {u : ChartPoint → ℝ} {f h : D.times × X → ℝ}

/-! ### Frame words in the coordinates -/

section Letters

theorem restrict_smooth (hu : ChartSmooth (slab S) u) :
    SmoothScalar A₂ (u ∘ incl : D.times × X → ℝ) := by
  have h : SmoothScalar A (u ∘ incl : D.times × X → ℝ) :=
    smooth_scalar (Optical.Lapse.chart_slab hu)
  exact model_etale.scalar h

/-- The frame derivatives in the Euclidean model are the letters in the coordinates `(t,x)`. -/
theorem euclidean_letter (hu : ChartSmooth (slab S) u) (μ : Fin 4) :
    Connection.D A₂ (D.euclidean.e μ) (u ∘ incl) = letter D.toFramed μ u ∘ incl := by
  have h : SmoothScalar A (u ∘ incl : D.times × X → ℝ) :=
    smooth_scalar (Optical.Lapse.chart_slab hu)
  exact funext fun q => (model_etale.D_map D.setting D.euclidean (hilbert_frame D.maximal) q
    h.mdifferentiable μ).trans (Framed.setting_D (hm := D.maximal) hu.smoothOn μ q)

/-- The frame words in the Euclidean model are the ordered words in the coordinates `(t,x)`. -/
theorem euclidean_word (hu : ClassB 0 S u) (w : List (Fin 4)) :
    composite A₂ D.euclidean.e w (u ∘ incl) = word D.toFramed w u ∘ incl := by
  induction w with
  | nil => rfl
  | cons μ w ih =>
    rw [composite_cons,ih,word_cons]
    exact D.euclidean_letter (D.wordB hu w).1.bounded.smooth μ

end Letters

/-! ### The classes of restrictions -/

/-- The scalar on the product is the restriction of a field in `ℋ`. -/
def RestrictsH (f : D.times × X → ℝ) : Prop := ∃ u, ClassH 0 S u ∧ f = u ∘ incl

/-- The scalar on the product is the restriction of a field in `𝒩`. -/
def RestrictsN (f : D.times × X → ℝ) : Prop := ∃ u, ClassN 0 S u ∧ f = u ∘ incl

variable {D}

namespace RestrictsH

theorem toN (hf : D.RestrictsH f) : D.RestrictsN f :=
  let ⟨u,hu,he⟩ := hf
  ⟨u,hu.toN D.length,he⟩

/-- Every word preserves `ℋ`. -/
theorem word (hf : D.RestrictsH f) (w : List (Fin 4)) :
    D.RestrictsH (composite A₂ D.euclidean.e w f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,D.wordH hu w,D.euclidean_word (hu.toN D.length).toClassB w⟩

theorem add (hf : D.RestrictsH f) (hh : D.RestrictsH h) : D.RestrictsH fun p => f p + h p := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hh
  exact ⟨_,hu.add hv,rfl⟩

theorem sub (hf : D.RestrictsH f) (hh : D.RestrictsH h) : D.RestrictsH fun p => f p - h p := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hh
  exact ⟨_,hu.sub hv,rfl⟩

theorem mul (hf : D.RestrictsH f) (hh : D.RestrictsH h) : D.RestrictsH fun p => f p * h p := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hh
  exact ⟨_,ClassH.mul hu.toC hv,rfl⟩

theorem const_mul (hf : D.RestrictsH f) (c : ℝ) : D.RestrictsH fun p => c * f p := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,ClassH.mul (ClassC.const c) hu,rfl⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → D.times × X → ℝ}
    (hF : ∀ i ∈ s, D.RestrictsH (F i)) : D.RestrictsH fun p => ∑ i ∈ s, F i p := by
  classical
  choose! u hu he using hF
  exact ⟨_,ClassH.sum s hu,funext fun p => Finset.sum_congr rfl fun i hi => congrFun (he i hi) p⟩

end RestrictsH

namespace RestrictsN

theorem smooth (hf : D.RestrictsN f) : SmoothScalar A₂ f := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact D.restrict_smooth hu.bounded.smooth

/-- A word with a spatial letter maps `𝒩` to `ℋ`. -/
theorem word (hf : D.RestrictsN f) (w : List (Fin 4)) (hw : ∃ i : Fin 3, i.succ ∈ w) :
    D.RestrictsH (composite A₂ D.euclidean.e w f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,(D.wordB hu.toClassB w).2 hw,D.euclidean_word hu.toClassB w⟩

/-- The normal derivative preserves `𝒩`. -/
theorem time (hf : D.RestrictsN f) : D.RestrictsN (D.euclidean.T f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,D.wordN hu 1,D.euclidean_word hu.toClassB [0]⟩

theorem gradient (hf : D.RestrictsN f) (i : Fin 3) :
    D.RestrictsH fun p => D.euclidean.d f p i := hf.word [i.succ] ⟨i,List.mem_singleton_self _⟩

theorem second (hf : D.RestrictsN f) (i j : Fin 3) :
    D.RestrictsH fun p => D.euclidean.d (fun q => D.euclidean.d f q j) p i :=
  hf.word [i.succ,j.succ] ⟨i,List.mem_cons_self⟩

theorem add (hf : D.RestrictsN f) (hh : D.RestrictsN h) : D.RestrictsN fun p => f p + h p := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hh
  exact ⟨_,hu.add hv,rfl⟩

theorem neg (hf : D.RestrictsN f) : D.RestrictsN fun p => -f p := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,hu.neg,rfl⟩

theorem const_mul (hf : D.RestrictsN f) (c : ℝ) : D.RestrictsN fun p => c * f p := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,ClassN.mul (ClassB.const c) hu,rfl⟩

/-- The spatial frame words preserve `𝒩`. -/
theorem spatial (hf : D.RestrictsN f) (W : List (Fin 3)) :
    D.RestrictsN (Recovery.LapseWords.dW D.euclidean W f) := by
  cases W with
  | nil => exact hf
  | cons i W =>
    rw [← Recovery.composite_spatial]
    exact (hf.word _ ⟨i,List.mem_cons_self⟩).toN

end RestrictsN

/-! ### The geometric fields -/

variable (D)

theorem connection_restricts (i : Fin 3) (α β : Fin 4) :
    D.RestrictsH fun p => D.euclidean.A i.succ p α β :=
  ⟨_,D.connection_entry i α β,funext fun p => congrFun (congrFun (D.euclidean_A i.succ p) α) β⟩

theorem temporal_restricts (α β : Fin 4) : D.RestrictsN fun p => D.euclidean.A 0 p α β :=
  ⟨_,D.temporal_entry α β,funext fun p => congrFun (congrFun (D.euclidean_A 0 p) α) β⟩

/-- The curvature matrices of the Euclidean model are those in the coordinates `(t,x)`. -/
theorem euclidean_F (μ ν α β : Fin 4) (q : D.times × X) :
    D.euclidean.F μ ν q α β = D.F (μ,ν,α,β) (incl q) := by
  refine Eq.trans ?_ (Framed.setting_F (hm := D.maximal) q (μ,ν,α,β))
  refine (D.euclidean.Fform_entry q _ _ α β).trans (Eq.trans ?_
    (D.setting.Fform_entry q _ _ α β).symm)
  refine congrArg (Connection.sign α * ·) ?_
  have he : ProductSlab.Etale A₂ A (id : D.times × X → D.times × X) := model_etale
  refine (SmoothMetric.jet_map D.euclidean.metric.toSmoothMetric D.setting.metric.toSmoothMetric
    he.mdiff he.extensions he.dim (fun _ _ _ => rfl) 0 q _).trans ?_
  refine congrArg (D.setting.metric.toSmoothMetric.jet 0 q) (funext fun i => ?_)
  fin_cases i <;> exact hilbert_frame D.maximal q _

theorem curvature_restricts (μ ν α β : Fin 4) :
    D.RestrictsH fun p => D.euclidean.F μ ν p α β := by
  refine ⟨D.F (μ,ν,α,β),?_,funext fun p => D.euclidean_F μ ν α β p⟩
  exact (ClassH.mul (ClassC.const (Connection.sign α)) (D.curvature_entry (μ,ν,α,β))).congr
    fun z hz => D.F_eq hz (μ,ν,α,β)

theorem euclidean_lapse : Curvature.lapse A₂ (hilbertMetric D.slabMetric) (cutClock D.times) =
    D.n ∘ incl := funext fun q => hilbert_lapse D.slabMetric q

/-- A word with a spatial letter maps the lapse to `ℋ`. -/
theorem lapse_word (w : List (Fin 4)) (hw : ∃ i : Fin 3, i.succ ∈ w) :
    D.RestrictsH (composite A₂ D.euclidean.e w
      (Curvature.lapse A₂ (hilbertMetric D.slabMetric) (cutClock D.times))) := by
  rw [D.euclidean_lapse]
  exact ⟨_,(D.wordB D.lapse_class w).2 hw,D.euclidean_word D.lapse_class w⟩

theorem lapse_time : D.RestrictsN (D.euclidean.T
    (Curvature.lapse A₂ (hilbertMetric D.slabMetric) (cutClock D.times))) := by
  rw [D.euclidean_lapse]
  exact ⟨_,D.word_rate D.lapse_class D.lapse_rate_class 0,D.euclidean_word D.lapse_class [0]⟩

theorem acceleration_restricts (i : Fin 3) : D.RestrictsH (D.euclidean.a i) := by
  refine ⟨_,ClassH.mul D.reciprocal_class.bounded
    ((D.wordB D.lapse_class [i.succ]).2 ⟨i,List.mem_singleton_self _⟩),funext fun p => ?_⟩
  have hp : 0 < Curvature.lapse A₂ (hilbertMetric D.slabMetric) (cutClock D.times) p :=
    lapse_pos (D.euclidean.timelike p)
  have h₁ := D.euclidean.d_lapse i p
  have h₂ : D.euclidean.d (Curvature.lapse A₂ (hilbertMetric D.slabMetric) (cutClock D.times)) p i =
      word D.toFramed [i.succ] D.n (incl p) := by
    rw [D.euclidean_lapse]
    exact congrFun (D.euclidean_word D.lapse_class [i.succ]) p
  have h₃ := congrFun D.euclidean_lapse p
  rw [h₂] at h₁
  change _ = (D.n (incl p))⁻¹ * word D.toFramed [i.succ] D.n (incl p)
  rw [h₁,← Function.comp_apply (f := D.n),← h₃,inv_mul_cancel_left₀ hp.ne']

variable {D}

/-! ### The wave operator -/

namespace RestrictsN

/-- The Laplacian of the leaves maps `𝒩` to `ℋ`. -/
theorem lap (hf : D.RestrictsN f) : D.RestrictsH (D.euclidean.lap f) :=
  RestrictsH.sum _ fun i _ => (hf.second i i).sub (RestrictsH.sum _ fun l _ =>
    (D.connection_restricts i l.succ i.succ).mul (hf.gradient l))

theorem dotA (hf : D.RestrictsN f) : D.RestrictsH (D.euclidean.dotA f) :=
  RestrictsH.sum _ fun i _ => (D.acceleration_restricts i).mul (hf.gradient i)

/-- The wave operator preserves `𝒩`. -/
theorem box (hf : D.RestrictsN f) : D.RestrictsN (D.euclidean.box f) := by
  have h := (hf.time.time.neg.add hf.lap.toN).add hf.dotA.toN
  exact (funext fun p => D.euclidean.wave_splitting hf.smooth p) ▸ h

end RestrictsN

end Curvature.LowReference.JetData
