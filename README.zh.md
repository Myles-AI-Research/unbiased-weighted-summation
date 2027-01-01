# 利用观测结果反馈进行无偏加权求和

[English](README.md)

假设一个问题有四种解读，每种解读的概率已知。给定其中任何一种，模型都能给出回答“是”的概率，但时间只够查看三种。第三次选哪一种，是否应该取决于前两次的答案？

**如果目标是尽量减小最坏情形下的标签误差，有时应该。** 固定方案和序贯方案都可以随机化，都能使用非线性输出，也都能看到所查询的精确概率。两类方案的输出都必须落在单位区间内，对每个输入都必须无偏，而且在每条执行路径上，读取不同位置的数量都受同一上限约束。对每个实例，将最优固定方案的最坏情形均方误差除以最优序贯方案的相应误差。这些比值的上确界落在 **[2/√3, 1.489]** 内，精确值仍未知。

[阅读论文《无偏加权求和中观测结果反馈的价值》](paper.pdf) · [LaTeX 源码](paper.tex) · [复编 PDF](BUILD.md) · [下载 v1.0.0](https://github.com/Myles-AI-Research/unbiased-weighted-summation/archive/refs/tags/v1.0.0.zip) · [校验和](SHA256SUMS)

[Aronow 和 Lopatto](https://arxiv.org/abs/2605.20572) 在期望样本量的约束下优化风险，[VAROPT](https://arxiv.org/abs/0803.0473) 研究对子集取平均的方差。本文要求每次运行都不得超过读取上限，并以最坏情形为准，比较两类最优调度方案。第 9 节还比较了协方差保证和反馈保证。对于四个权重 (1,1,2,2)/6，允许读取三次时，常规 VAROPT 调整权重给出的风险是 1/36。这里最优固定风险约为 0.0202210，最优自适应风险约为 0.0201457。两个最优值之差仅占固定风险的 0.372% 至 0.374%。在另一族实例中，风险降幅趋近 13.4%。这些数字比较的是最大均方误差，不能据此预测速度或准确率能提高多少。

## 已得到的结论

- 只读一两次时，反馈无益。只要预算更大但仍小于维数，就存在由正权重构成的某个开集，使反馈能严格改善结果。各权重相等时，任何预算下两者都打平。见命题 4 和定理 14。
- 当有许多单位权重、一个小权重且只漏读一项时，两种渐近风险都有显式表达式。小权重达到单位权重的 2/3 时，极限中的优势就会消失。若尾部权重分散，这一门槛为 1/2。定理 5、12 和 13 描述了这些极限，以及对较大权重作扰动的情形。
- 第 4 节的固定方案选取读取集合时无需知道任何答案。简明的有理数版本保证风险比不超过 3/2，精细版本给出 1.489。定理 11 求出了另一个精确且不可改进的常数 2√33−10，用于在指定锚点条件下与独立符号下界比较。第 4.8 节说明了为什么它不可能是放弃反馈的代价。
- 单模型实验没有提供训练学生模型的可靠理由。与拟合出的固定方案相比，反馈方案经常胜出，但一个成本低廉的固定替代方案也很有竞争力。完全展开的教师模型未能通过对照检查。没有训练学生模型。

## 运行估计器

示例需要 Python 3.11 或更高版本。传入整数或有理数权重即可进行精确运算。下标从零开始。以下示例只用标准库。

```python
from fractions import Fraction as Q
from random import Random
from sampler import plan
from four_live import sample

rng = Random(2026)
values = [Q(1, 10), Q(9, 10), Q(3, 5), Q(2, 5)]
weights = plan([1, 1, 2, 2], 3, rng, sharp=True)
assert len(weights) == 3 and sum(weights.values()) == 1
fixed = sum(mass * values[i] for i, mass in weights.items())
seen = []
def read(i):
    assert i not in seen
    seen.append(i)
    return values[i]
sequential = sample(read, rng, feedback=True)
assert len(seen) == 3 and 0 <= sequential <= 1
print(float(fixed), float(sequential))
```

`plan` 实现了用于一般比较的方案。对某个具体实例，它未必是最优固定方案。设置 `sharp=True` 时，[quadratic.py](quadratic.py) 在由 √33 生成的数域中处理最后一次决策，用精确比较逐步细化随机抽样。仅在显示时转换为浮点数。理想化分析假定各次随机选择独立且服从均匀分布。这里给伪随机数生成器设置种子，使演示可以重复。

[four_live.py](four_live.py) 实现了针对上述四个指定权重且已经核验的两种策略。[sampler.py](sampler.py) 还借助预言机实现了命题 6 中有限情形的反馈界。[families.py](families.py) 以浮点运算实现大预算极限下仅有一个小权重时的平均化规则，并检查规模是否满足一个充分条件。若不满足该条件，请使用通用固定方案。定理 13 的规则是手稿中给出的渐近构造。

## 复现各项检查

将压缩包原样解压，不改动其中的文件，在解压后的根目录运行以下命令。固定版本的科学计算包请配合 Python 3.13 使用。清单覆盖分发的全部文件，清单本身除外。请使用单独的虚拟环境，并保持 Python 断言开启。参考运行使用 Python 3.13。快速检查不依赖外部软件包。

```sh
python -B verify.py --quick
python -m pip install -r requirements.txt
python -B verify.py
```

完整的 Python 检查先在内存中重新生成两个多项式证明文件，比对源码文本，再运行精确证书检查和数值回放。单独的 [PDF 构建流程](BUILD.md) 使用 JMLR 官方预印本样式和 Tectonic。样式文件从指定的固定来源获取并单独校验。压缩包包含已编译的论文、全部绘图指令和源码。不同平台的计算内核和浮点运算存在差异，可能影响计时、末位数字和锥优化求解器的行为。

| 入口 | 覆盖范围 |
| --- | --- |
| [four.py](four.py), [padding.py](padding.py) | 涵盖全部读取顺序的有理数决策树对偶、连续情形的多项式证书，以及添加大权重时所需的非负输出对偶。无需锥优化求解器。 |
| [bounds.py](bounds.py), [sharp.py](sharp.py) | 消去分母后的方差多项式、带符号的二次数域系数、中间五分之一区间之外的加强界，以及标量常数。 |
| [test_sampler.py](test_sampler.py), [test_sharp.py](test_sharp.py), [prior.py](prior.py) | 核查 200 个有理数实例和 52 个二次数域实例中小规模分布的全部情形及切分，另检查叶节点的后验分布和极端的几率值。这些测试是对一般论证的补充。 |
| [design.py](design.py) | 对四个二元条目、三次读取的情形做数值锥优化。利用对称化后的一致性。在实数输入上评估条件均值延拓。一般自适应延拓尚未被证实最优。 |
| [analyze.py](analyze.py), [audit.py](audit.py), [recheck.py](recheck.py) | 根据随附的观测数据回放拟合方案和简单方案，比较成本，检查门控条件及预先冻结的阈值。 |

## Lean 4

工具链为 Lean 4.33.1。Lake 文件将 Mathlib 固定在提交 `0df444a360eaa60ab8c11dca51a86af692955474`。安装 Lean 和 Lake 后，在本目录的 Bash 环境中运行以下命令。

```sh
lake update
lake exe cache get
lake env bash check_lean.sh
```

如果已有对应版本的 Mathlib 构建产物，请将 Mathlib 及其各项依赖的 `.lake/build/lib/lean` 目录的绝对路径加入 `LEAN_PATH`，然后直接运行 `bash check_lean.sh`。脚本会打印临时构建目录。每个文件最多用两个 Lean 工作线程编译，随后在各模块的导入环境中运行工具链自带的 `leanchecker`。这会用 Lean 内核回放本地声明，不会独立验证编译器，也不会重新构建全部依赖项的证明。打印的公理清单应只含 `propext`、`Classical.choice` 和 `Quot.sound` 中的若干项，或为空。也可以逐个文件检查，例如运行 `lake env lean -j2 Proof.lean`。

| 文件 | 主要声明与核验边界 |
| --- | --- |
| [Proof.lean](Proof.lean) | `Prior.adaptive` 证明以符号为输入的有限表的下界。翻转一个隐藏比特时，终端权重与输出必须保持不变，此外还须满足指定的归一化条件、均值条件和隐藏系数界。`Prior.fixed_bound` 处理任意只漏读一项的固定表。`LastRead.feedback_bound` 证明命题 6 中实数输入的输出范围、均值和风险。`Comparison.separation` 在一个显式标量不等式成立时把这两项结果结合起来。`finite_parameters` 检查 b = 1000、s = 1/1000、倍数为 1.135 时该不等式成立。对于只漏读一项的自适应表，`PairPrior.bound` 证明相关双符号检验，前提是翻转漏读的比特不改变漏读概率和叶节点值，并满足归一化条件、逐点均值条件及风险上界。`PairPrior.opposite` 和 `PairPrior.stable` 将其分别用于引理 9 和第 4.8 节最后一个分组下界。 |
| [Trace.lean](Trace.lean) | `Trace.unbiased` 和 `Trace.potential` 在由上述标量转移构成的有限树上证明递归三角形恒等式。`Selection.loss` 和 `Selection.select` 利用稳定性不等式选出一个足够接近的终端向量。还核查了两种补全的论证，以及数值填充所给出的推论。 |
| [Upper.lean](Upper.lean) | 有理数构造。核验非负多项式分解、参数与系数界、成员与锚点的方差、标量后验及比较步骤。源码由 [make_upper.py](make_upper.py) 和 [scalar.inc](scalar.inc) 生成。 |
| [Sharp.lean](Sharp.lean) | 连续矩形区域上的精细终端多项式，使用满足 t² = 33 的非负实根。`Sharp.certify`、`barrier`、`posterior`、`comparison`、`stability` 和 `contradiction` 核查相应的代数步骤。源码由 [make_sharp.py](make_sharp.py) 和 [sharp.inc](sharp.inc) 生成。 |
| [Phases.lean](Phases.lean) | 第 3、5、6 节中的端点、交点、最小化和条件风险恒等式。包括三个可能结果下的条件期望，以及定理 13 的中心和边缘计算。 |
| [Four.lean](Four.lean) | 对所有输入计算两种实际的二元查询规则及其输出。以整数为单位检查归一化、输出范围、均值和风险界，不引入额外公理。 |

**仅部分形式化。** 对所有算法取下确界的完整论证和极限定理尚未形式化。论文给出了从任意随机化过程到表的过渡、树与分组的构造、引理 10 中多条目先验的条件分布计算、分析估计、这些论证的组合以及极限推导。连续四条目情形的证书、树上的对偶优化和中间区间以外的多项式加强都使用 Python 精确运算。没有任何完整定理依赖数值锥优化的拟合结果。

## 复现模型实验

[rows.jsonl](rows.jsonl) 包含 32 条开发样本和 128 条原始测试样本。[holdout.jsonl](holdout.jsonl) 另含 64 条均衡的求和样本，其无序操作数对均未在原数据中出现，随后还有四条颠倒顺序的对照样本。每条记录保存任务和行号、二元真值、四个权重、四个条件概率、三项对照、提示词长度及实测秒数。耗时数组依次记录直接作答、根节点、四次续写、强制符号和占位提示词。[batch.jsonl](batch.jsonl) 包含一次预热和 16 组配对计时。每个调度方案都保存总秒数、根节点之后的秒数、拟合秒数、输出和四个概率，未查询的条目标为 null。比较使用同一预言机的方案时，请采用串行观测。在量化后端上，串行与批量计算的概率可能不同。

两个原始测试集中的提示词各不相同。求和集的 64 条提示词只包含 63 个无序数对，因为第 17 行和第 35 行用了相同的两个数，顺序相反。删掉其中任意一行后，与固定顶点拟合方案相比，反馈方案在 63 次中胜出 47 次，与前两项加尾部的方案相比，在 63 次中胜出 26 次。新增的均衡集包含 64 个互不相同的无序数对，在原数据中都没有出现过。

数值回放无需模型。要重复推理，请使用本地编译的 `llama-cpp-python==0.3.19` CPU 版、上文所列依赖和 [Qwen2.5-0.5B-Instruct Q4_K_M 模型](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/blob/main/qwen2.5-0.5b-instruct-q4_k_m.gguf)，其 SHA-256 为 `74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db`。底层批处理代码使用该绑定的内部接口。将 `MODEL` 设为本地 GGUF 文件路径。请把输出重定向到新文件，以保留存档数据。

```sh
python -B -X utf8 probe.py "$MODEL" > new-rows.jsonl
python -B -X utf8 batch.py "$MODEL" > new-batch.jsonl
python -B -X utf8 holdout.py "$MODEL" > new-holdout.jsonl
python -B -X utf8 analyze.py new-rows.jsonl
```

原始运行使用两个 CPU 线程，没有使用 GPU。提示词由脚本生成。分支与答案的分数都是在限定选项上计算的 softmax 概率。实验仅覆盖一个两步解码器、两项合成任务和一个小型量化模型，分别衡量标签误差与任务质量。先探索性地检查阈值，再用额外数据评估。仓库不包含模型权重或私有数据集。

## 复用

适用范围、署名与例外见 [NOTICE.md](NOTICE.md)。原创代码与 Lean 源码采用 [MIT 许可](LICENSE)。手稿辅助工具保留[各自的 MIT 声明](STYLE-LICENSE)。论文、论文源文本和插图以及文档采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。请注明 *The value of outcome feedback in unbiased weighted summation*、[v1.0.0](https://github.com/Myles-AI-Research/unbiased-weighted-summation/tree/v1.0.0)，并标明改动。模型、JMLR 官方样式、字体和其他第三方依赖各自沿用原有条款。OpenAI Codex 协助了研究、写作和核验。
